#pragma once
#include "host.h"

struct Case {
    int id=-1, n=32;
    double phase=0, diameter=.001, dt=.0005, x=mid, y=mid;
    double ux=0,uy=0,vx=0,vy=0;
    string profile="quadratic";
    double length=0;
    int moving=0;
    double dx() const {return .083/n;}
    double r() const {return diameter*.5;}
    double slip() const {return hypot(ux-vx,uy-vy);}
    Particle initial(Grid &g) const {
        Particle p;
        p.start(g,float(x),float(y),float(diameter),float(dx()),float(vx),float(vy));
        return p;
    }
};

vector<Case> read_cases() {
    ifstream f("cases.csv");
    string s;
    getline(f,s);
    vector<Case> result;
    while(getline(f,s)){
        replace(s.begin(),s.end(),',',' ');
        istringstream in(s);
        Case c;
        double angle,relative,shear,v;
        require(bool(in>>c.id>>c.n>>c.phase>>c.diameter>>c.dt>>c.x>>c.y>>angle>>relative
                       >>shear>>v>>c.profile>>c.length>>c.moving),"bad case");
        c.diameter*=.001; c.dt*=.001; c.x+=mid; c.y+=mid; c.length*=.001;
        angle*=numbers::pi/180.; relative*=numbers::pi/180.;
        c.ux=shear*cos(angle); c.uy=shear*sin(angle);
        c.vx=v*cos(angle+relative); c.vy=v*sin(angle+relative);
        require(c.id==int(result.size()) && c.phase>=0 && c.phase<1 &&
                c.diameter>0 && c.r()<c.dx() && c.dt>0,"invalid case");
        result.push_back(c);
    }
    require(result.size()==840,"incomplete matrix");
    return result;
}

double shape(const Case &c,double h) {
    if(h<=0) return 0;
    if(c.profile=="linear") return h;
    if(c.profile=="quadratic") return h*h;
    const double t=h/c.length;
    if(c.profile=="exp2") return -expm1(-t*t);
    if(c.profile=="tanh2") return tanh(t*t);
    if(c.profile=="square") {double s=-expm1(-t); return s*s;}
    if(c.profile=="low" || c.profile=="high"){
        // Smooth monotone step with all derivatives zero at both endpoints.
        if(t>=1) return 1;
        double e=log(1.5)/4*(c.profile=="low"?1:-1);
        double logit=(1-e)/(1-t)-(1+e)/t;
        return 1/(1+exp(-logit));
    }
    throw runtime_error("unknown shape");
}

struct Diagnostics {
    double max_w=0,max_face=0,flux_cells=0;
};

// Open-face z samples, open-area means on horizontal faces. First three
// layers suffice for the primary matrix. amp multiplies the profile directly.
void manufacture(Grid &g, const Case &c, double amp, int layers=3) {
    double b=2+c.phase, dx=c.dx();
    g.B.fill(float(b));
    const double x=float(c.x), y=float(c.y);
    for(int k=2;k<2+layers;++k) {
        const double lower=max(0.,(k-b)*dx), upper=(k+1-b)*dx;
        const double w0=amp*shape(c,lower), w1=amp*shape(c,upper);
        const double slope=.5*(w1-w0)/(upper-lower), shear=.5*(upper+lower)/c.r();
        for(int j=0;j<W;++j) for(int i=0;i<W;++i) {
            const int p=i+j*W+k*T;
            g.U[p]=float(c.ux*shear-(i-.5-x)*dx*slope);
            g.U[TOT+p]=float(c.uy*shear-(j-.5-y)*dx*slope);
            g.U[2*TOT+p+T]=float(w1);
        }
    }
}

Diagnostics footprint(const Grid &g,const Case &c) {
    // Includes both x and y faces of all four interpolation columns, even
    // faces with zero weight, over three levels. No hidden far-field cap.
    Diagnostics d;
    for(int j=int(c.y);j<=int(c.y)+1;++j) for(int i=int(c.x);i<=int(c.x)+1;++i) {
        for(int k=2;k<=4;++k) {
            const int p=i+j*W+k*T;
            double u=g.U[p],u1=g.U[p+1],v=g.U[TOT+p],v1=g.U[TOT+p+W];
            double w=g.U[2*TOT+p],w1=g.U[2*TOT+p+T];
            double opening=k==2 ? 1-c.phase : 1;
            double defect=opening*(u1-u+v1-v)+w1-w;
            d.max_w=max(d.max_w,abs(w1));
            d.max_face=max({d.max_face,abs(u),abs(u1),abs(v),abs(v1),abs(w1)});
            d.flux_cells=max(d.flux_cells,abs(defect)*c.dt/c.dx());
        }
    }
    return d;
}
