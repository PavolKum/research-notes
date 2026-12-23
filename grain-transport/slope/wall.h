#pragma once
#include <math.h>

#ifdef __CUDACC__
#define WALL_FN __host__ __device__ inline
#else
#define WALL_FN inline
#endif

namespace wall {
template<class R> struct Vec {
    R x,y,z;
    WALL_FN Vec operator+(Vec b) const {return {x+b.x,y+b.y,z+b.z};}
    WALL_FN Vec operator-(Vec b) const {return {x-b.x,y-b.y,z-b.z};}
    WALL_FN Vec operator*(R a) const {return {x*a,y*a,z*a};}
    WALL_FN R dot(Vec b) const {return x*b.x+y*b.y+z*b.z;}
    WALL_FN R length() const {return sqrt(dot(*this));}
};

template<class R> struct Grid {
    int w,depth;
    const R *bed;
    const R *data; // [component][k][j][i], velocity or acceleration
};

template<class R> struct Plane {
    R base, bx, by, h; // h = vertical clearance in cells, not normal distance
    Vec<R> n;
};

template<class R> WALL_FN R lerp(R a,R b,R x) {return a+(b-a)*x;}

// Interior only. Excludes dry sentinels. Caller supplies a locally planar,
// deeply submerged patch (upper donors must also be below the free surface).
template<class R> WALL_FN bool plane(Grid<R> g,Vec<R> p,Plane<R>& b){
    int w=g.w;
    if(!(p.x>=1 && p.y>=1 && p.x<w-2 && p.y<w-2 && p.z>=1 && p.z<g.depth-2)) return false;
    int i=int(p.x),j=int(p.y);
    R a=p.x-i,c=p.y-j;
    auto q=g.bed+i+w*j;
    b.base=lerp(lerp(q[0],q[1],a),lerp(q[w],q[w+1],a),c);
    b.bx=lerp(q[1]-q[0],q[w+1]-q[w],c);
    b.by=lerp(q[w]-q[0],q[w+1]-q[1],a);
    b.h=p.z-b.base;
    Vec<R> d={-b.bx,-b.by,1};
    b.n=d*(R(1)/d.length());
    return b.base>=1 && b.base<g.depth-3 && b.n.z>=R(.7);
}

enum Kind { Column, Normal, Flux, Pressure };

// For a trial centre already advanced in cell coordinates. gap is signed
// distance to the local plane minus sphere radius, both in cells. For a
// slope this corrects position along the normal as well as velocity.
template<class R> WALL_FN void contact(Vec<R>& p,Vec<R>& v,Vec<R> n,R gap,R mu){
    if(gap>=0) return;
    p=p-n*gap;
    R inward=-v.dot(n);
    if(inward<=0) return;
    v=v+n*inward;
    R scale=1-mu*inward/(R(1.e-10)+v.length());
    v=v*(scale>0?scale:R(0));
}

template<class R> WALL_FN void accumulate(R *p,R v) {
#ifdef __CUDA_ARCH__
    atomicAdd(p,v);
#else
    *p+=v;
#endif
}

// On each staggered xy column use the first two uncut samples with
// vertical distance at least half a cell. Interpolate f(l)/l in l.
// One common stencil for gather and transpose, derivatives at fixed h.
// No writes until geometry is validated, including on scatter failure.
template<bool Scatter,class R>
WALL_FN bool transfer(Grid<R> g,Vec<R> p, Kind kind,Vec<R>& value,
                      R *reaction=nullptr,Vec<R>* wallShare=nullptr) {
    Plane<R> b;
    if(!plane(g,p,b) || !(b.h>=R(-1.e-5) && b.h<=R(1.5))) return false;
    R h=b.h>0?b.h:R(0);
    int w=g.w, slab=w*w;
    if(Scatter && (!reaction || !wallShare)) return false;
    if(!Scatter && !g.data) return false;
    if(!Scatter) value={};
    Vec<R> deposited={};
    // Validate all columns before the first atomic. Skip this prepass on gather.
    for(int pass=Scatter?0:1;pass<=1;pass++){
        for(int d=0;d<(kind==Flux?2:3);++d){
            R x=p.x+(d==0?R(.5):0), y=p.y+(d==1?R(.5):0);
            int i=int(x),j=int(y), stride=d==0?1:(d==1?w:0);
            Vec<R> e={R(d==0),R(d==1),R(d==2)};
            // At a knot use the mean of both one-sided derivatives.
            bool knotX=kind==Flux && d==0 && x==i;
            bool knotY=kind==Flux && d==1 && y==j;
            for(int iy=knotY?-1:0;iy<2;++iy) for(int ix=knotX?-1:0;ix<2;++ix){
                int f=i+ix+w*(j+iy);
                R l=g.bed[f],r=g.bed[f-stride],base=(l+r)*R(.5);
                if(!(l>=1 && r>=1 && l<g.depth-3 && r<g.depth-3)) return false;
                int k=int(ceil(d==2?base+R(.5):(l>r?l:r)));
                if(k<1 || k+1>=g.depth-1) return false;
                if(pass==0) continue;
                R a=k+(d==2?R(0):R(.5))-base;
                R wx=ix?x-i:1-(x-i), wy=iy?y-j:1-(y-j), wxy=wx*wy;
                R dw=d==0?(ix?wy:-wy):(iy?wx:-wx);
                if(knotX) dw=R(.5)*ix*wy;
                if(knotY) dw=R(.5)*iy*wx;
                for(int s=0;s<2;++s){
                    // f(h) = h*A + h^2*B. ca,cb contribute to A,B per donor.
                    R ca=s?-a/(a+1):(a+1)/a, cb=s?1/(a+1):-1/a;
                    R u=h*(ca+h*cb);
                    Vec<R> K=e*(wxy*u);
                    if(kind==Normal) K=K-b.n*(b.n.dot(e)*wxy*h*ca);
                    if(kind==Flux){
                        R slope=d==0?b.bx:b.by;
                        K.z=slope*wxy*u-dw*h*h*(ca/R(2)+h*cb/R(3));
                    }
                    if(kind==Pressure) K=e*(wxy*(s?h-a:a+1-h));
                    int index=d*g.depth*slab+f+(k+s)*slab;
                    if(Scatter){
                        R v=K.dot(value);
                        accumulate(reaction+index,v);
                        deposited=deposited+e*v;
                    }else{
                        value=value+K*g.data[index];
                    }
                }
            }
        }
    }
    if(Scatter) *wallShare=value-deposited;
    return true;
}
} // namespace wall
#undef WALL_FN
