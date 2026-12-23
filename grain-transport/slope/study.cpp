// One synthetic patch, no fluid solver. C++14 host driver.
#include "wall.h"
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
using namespace std;
using V=wall::Vec<double>;
using VF=wall::Vec<float>;
constexpr int W=80, Z=52, T=W*W, TOT=T*Z;
constexpr double dt=.0005, rho=1.59, grav=9.81*(1-1/rho), pi=3.141592653589793;
double sq(double x){return x*x;}
V dbl(VF v){return {v.x,v.y,v.z};}
VF flt(V v){return {float(v.x),float(v.y),float(v.z)};}
void check(bool ok,const char*what){if(!ok){cerr<<"FAIL "<<what<<endl; exit(2);}}

namespace frozen {
constexpr int RESTSTEPS=0,CONTACT=1;
constexpr float BED_SCALE=0;
#define F float
#define __device__
#define __global__
struct Index{int x;};
Index blockIdx{0},threadIdx{0},blockDim{1};
float rsqrtf(float x){return 1/sqrtf(x);}
void atomicAdd(float*p,float x){*p+=x;}
#include "frozen.inc"
#undef F
#undef __device__
#undef __global__
}

enum Method { Replay, Damp, Col, NT, DW, Exact, Original, ExactOld };
const char *name[]={"replay","dampW","column","NT","flux","exact","original","exactOld"};
const Method methods[]={Replay,Damp,Col,NT,DW};
enum Field { Still, Shear, Cross, Strain, Mixed, Sat, Jet, Climb, Pressure, Hidden, Push };
const char *fieldName[]={"still","shear","cross","strain","mixed","sat","jet","climb","pressure","hidden"};
struct Frame {
    int cells;
    double dx,diam,m,deg,b0,hand;
    V p,n,t,b; // grid point, normal, uphill, oriented transverse
    Frame(int cells_,double mm,double slope,double angle,V phase,double parity=1):
      cells(cells_),dx(.083/cells),diam(.001*mm),m(slope),deg(angle),b0(20+phase.z),hand(parity){
        double c=cos(deg*pi/180),s=sin(deg*pi/180),z=1/sqrt(1+m*m);
        n={-c*m*z,-s*m*z,z}; t={c*z,s*z,m*z}; b={-s*hand,c*hand,0};
        p={40+phase.x,40+phase.y,b0+diam/(2*dx*z)};
    }
    double bed(double x,double y)const{return b0-((x-p.x)*n.x+(y-p.y)*n.y)/n.z;}
    double gap(V x)const{return (x.z-bed(x.x,x.y))*n.z*dx-diam/2;}
    V local(V u)const{return {u.dot(t),u.dot(b),u.dot(n)};}
    // Analytic continuum truth. scale multiplies strain or jet amplitude only.
    V field(Field f,V x,double scale=1)const{
        V dr=(x-p)*dx;
        double s=dr.dot(t), y=dr.dot(b), h=dr.dot(n)+diam/2;
        if(f==Pressure) return n*(1.2+180*dr.dot(n))+t*(.25-70*s)+b*(.1+25*y);
        if(f==Push) return n*20;
        if(h<=0 || f==Still) return {};
        V skew=t*.8+b*.6;
        if(f==Climb) return t*min(25*h,.20);
        if(f==Shear) return t*(.16*h/(diam/2));
        if(f==Cross) return b*(.16*h/(diam/2));
        if(f==Sat) return skew*(.20*(-expm1(-h/.00085)));
        if(f==Strain || f==Mixed){
            V q=(n*h-t*s-b*y)*(scale*30000*h);
            if(f==Mixed) q=q+skew*(.04*h/(diam/2));
            return q;
        }
        // Streamfunction construction: u_n=F(h) cos(ks), u_t=-F'(h) sin(ks)/k.
        double k=1/.0016, a=1/.0011, e=exp(-a*h);
        double v=.16*scale*sq(1-e), dv=.32*scale*(1-e)*e*a;
        if(f==Hidden){
            double L=dx/2, z=h/L;
            if(z>=1 || z<1e-12 || z>1-1e-12) return {};
            v=.15*64*pow(z*(1-z),3);
            dv=.15*192*sq(z*(1-z))*(1-2*z)/L;
        }
        return n*(v*cos(k*s))-t*(dv*sin(k*s)/k);
    }
};

// Synthetic point samples use the frozen open-face test. The alternate supplier
// uses a 2x2 Gauss average on the open rectangle (a sensitivity, not a solver).
float bedF[T],dataF[3*TOT],accF[3*TOT];
double bedD[T],dataD[3*TOT];
wall::Grid<float> gridF{W,Z,bedF,dataF};
wall::Grid<double> gridD{W,Z,bedD,dataD};
double component(V v,int d){return d==0?v.x:(d==1?v.y:v.z);}
V unit(int d){return {double(d==0),double(d==1),double(d==2)};}
void fillPatch(const Frame& a,Field field,bool mean=false,bool full=false){
    int lo=full?0:36, hi=full?W:45, zlo=full?0:16, zhi=full?Z:29;
    for(int j=lo;j<hi;++j) for(int i=lo;i<hi;++i){
        int l=i+j*W;
        bedD[l]=a.bed(i,j);bedF[l]=float(bedD[l]);
        for(int d=0;d<3;++d){
            double b=max(bedD[l],a.bed(i-(d==0),j-(d==1)));
            for(int k=zlo;k<zhi;++k){
                int f=l+k*T+d*TOT;
                V x={i-.5*(d==0),j-.5*(d==1),k+.5*(d!=2)};
                double val=0;
                if((d==2?k:k+1)>b){
                    if(!mean) val=component(a.field(field,x),d);
                    else{
                        V u=unit(d==0?1:0), v=unit(d==2?1:2);
                        if(d!=2 && b>k){
                            x.z=.5*(b+k+1);
                            v=v*(k+1-b);
                        }
                        double h=.5/sqrt(3.);
                        for(double r:{-h,h})for(double s:{-h,h})
                            val+=.25*component(a.field(field,x+u*r+v*s),d);
                    }
                }
                dataD[f]=val;dataF[f]=float(val);
            }
        }
    }
}

wall::Kind rule(Method m){return m==Col?wall::Column:(m==NT?wall::Normal:wall::Flux);}
V sample(Method m,V x,bool pressure=false,float *src=dataF){
    if(m==Replay || m==Damp || m==Original){
        VF q=flt(x);
        float base=frozen::bed(bedF,q.x,q.y), z=max(q.z,base+.5f);
        float s=pressure?1.f:min(1.f,max(0.f,2*(q.z-base)));
        return {s*frozen::sample(src,0,q.x,q.y,z),s*frozen::sample(src,1,q.x,q.y,z),
            (m==Damp?s:1.f)*frozen::sample(src,2,q.x,q.y,z)};
    }
    VF v;
    auto grid=gridF;
    grid.data=src;
    check(wall::transfer<false>(grid,flt(x),pressure?wall::Pressure:rule(m),v),"invalid donor");
    return dbl(v);
}
V sample64(Method m,V x,bool pressure=false){
    V v;
    check(wall::transfer<false>(gridD,x,pressure?wall::Pressure:rule(m),v),"invalid double donor");
    return v;
}

double drag(double diam,double speed){
    return 18.e-6/(rho*diam*diam)*(1+.15*pow(speed*diam*1.e6,.687));
}
V trial(double diam,V v,V fluid,V drive,V press){
    double D=drag(diam,(fluid-v).length());
    return (v+(drive+V{0,0,-grav}+press*(1/rho)+fluid*D)*dt)*(1/(1+dt*D));
}
struct State {V x,v;};
State step(const Frame& a,State s,V fluid,V drive,V press,bool old){
    V v=trial(a.diam,s.v,fluid,drive,press);
    V p=s.x+v*(dt/a.dx);
    double gap=old?p.z-a.bed(p.x,p.y)-a.diam/(2*a.dx):a.gap(p)/a.dx;
    if(!old) wall::contact(p,v,a.n,gap,.06);
    else if(gap<0){
        double speed=max(0.,-v.dot(a.n));
        v=v+a.n*speed;
        v=v*max(0.,1-.06*speed/(1.e-10+v.length()));
        p.z-=gap;
    }
    return {p,v};
}

struct Output {
    ofstream samples,thresholds,paths,controls;
    explicit Output(string label):samples(label+"_samples.csv"),thresholds(label+"_onset.csv"),
      paths(label+"_paths.csv"),controls(label+"_controls.csv"){
        for(auto f:{&samples,&thresholds,&paths,&controls}){
            f->exceptions(ios::badbit|ios::failbit);
            *f<<setprecision(11);
        }
        samples<<"phase,x,y,f,n,diam_mm,slope,angle,layout,field,method,t,b,normal,true_t,true_b,true_n,wall_n,wall_speed,fp32_delta,q90,mirror,reversal\n";
        thresholds<<"phase,n,diam_mm,slope,angle,layout,field,method,ref_root,root,wrong_out,wrong_in,fp_out,fn_out,wrong_tie,wide_min_gap_nm,wide_max_gap_nm\n";
        paths<<"phase,n,diam_mm,slope,angle,case,method,seconds,start_z_mm,end_z_mm,rise_mm,uphill_mm,across_mm,xy_path_mm,min_gap_um,max_gap_um,detached_s,gt5_s,legacy_gt5_s,min_vn,peak_vn\n";
        controls<<"check,value,limit\n";
    }
    void control(const string& label,double x,double limit){
        controls<<label<<','<<x<<','<<limit<<endl;
        check(isfinite(x)&&x>=0&&x<=limit,label.c_str());
    }
};
struct Basis { V shear,normal,jet,pressure; };
V axisPoint(const Frame& a){return {a.p.x,a.p.y,a.b0};}
void samples(Output& o,const Frame& a,V phase,int id,bool mean,array<Basis,6>& bank){
    Frame quarter(a.cells,a.diam*1000,a.m,a.deg+90,{-phase.y,phase.x,phase.z});
    Frame mirror(a.cells,a.diam*1000,a.m,-a.deg,{phase.x,-phase.y,phase.z},-1);
    for(Field f:{Still,Shear,Cross,Strain,Mixed,Sat,Jet,Pressure}){
        bool accel=f==Pressure;
        V ref=a.field(f,a.p),truth=a.local(ref);
        V q[5],r[5],rev[5];
        fillPatch(quarter,f,mean);
        for(Method m:methods) q[m]=quarter.local(sample(m,quarter.p,accel));
        fillPatch(mirror,f,mean);
        for(Method m:methods) r[m]=mirror.local(sample(m,mirror.p,accel));
        fillPatch(a,f,mean);
        for(int d=0;d<3;d++) for(int k=16;k<29;k++) for(int j=36;j<45;j++) for(int i=36;i<45;i++)
            dataF[d*TOT+k*T+j*W+i]*=-1;
        for(Method m:methods) rev[m]=sample(m,a.p,accel);
        fillPatch(a,f,mean);
        auto record=[&](Basis& entry,V u){
            if(f==Strain) entry.normal=u*(1/truth.z);
            if(f==Mixed) entry.shear=u-entry.normal*(30000*sq(.5*a.diam));
            if(f==Jet) entry.jet=u*(1/truth.z);
            if(accel) entry.pressure=u;
        };
        record(bank[Exact],ref);
        for(Method m:methods){
            V u=sample(m,a.p,accel), local=a.local(u), wall=sample(m,axisPoint(a),accel);
            record(bank[m],u);
            double diff=(m>=Col)?(u-sample64(m,a.p,accel)).length():-1;
            check(isfinite(u.length()+wall.length()+diff),"nonfinite sampler");
            o.samples<<id<<','<<phase.x<<','<<phase.y<<','<<phase.z<<','<<a.cells<<','<<1000*a.diam<<','
                <<a.m<<','<<a.deg<<','<<(mean?"mean":"point")<<','<<fieldName[f]<<','<<name[m]<<','
                <<local.x<<','<<local.y<<','<<local.z<<','<<truth.x<<','<<truth.y<<','<<truth.z<<','
                <<wall.dot(a.n)<<','<<wall.length()<<','<<diff<<','<<(q[m]-local).length()<<','
                <<(r[m]-local).length()<<','<<(u+rev[m]).length()<<'\n';
        }
    }
}

// Use the sampled basis vectors in double force arithmetic. All samplers
// are linear in the array data for a fixed geometry. No onset fitting.
double gap1(const Frame& a,const Basis& q,int test,double amp){
    V u=test==0?q.normal*amp:(test==1?q.normal*amp+q.shear:(test==2?q.jet*amp:V{}));
    V p=test==1?q.pressure:(test==3?q.pressure*amp:V{});
    V v=trial(a.diam,{},u,{},p);
    return v.dot(a.n)*dt; // signed pre-contact gap from rest
}
double root(const Frame& a,const Basis& q,int test){
    double lo=0, hi=test==3?64:4;
    if(gap1(a,q,test,lo)>=0) return 0;
    if(gap1(a,q,test,hi)<=0) return -1;
    for(int it=0;it<55;it++){
        double mid=.5*(lo+hi);
        if(gap1(a,q,test,mid)>0) hi=mid; else lo=mid;
    }
    return hi;
}
void onset(Output& o,const Frame& a,int id,bool mean,const array<Basis,6>& bank){
    const char* testName[]={"strain","mixedP","jet","pressure"};
    for(int t=0;t<4;t++){
        double ref=root(a,bank[Exact],t);
        check(ref>0 && abs(gap1(a,bank[Exact],t,ref))<1e-16,"reference root");
        for(Method m:methods){
            double v=root(a,bank[m],t);
            int fp=0,fn=0,near=0,tie=0;
            double ming=1.,maxg=-1.;
            for(double c:{0.,.75,.88,.95,1.,1.05,1.12,1.25,2.}){
                double expected=gap1(a,bank[Exact],t,ref*c);
                double g=gap1(a,bank[m],t,ref*c);
                check(isfinite(g),"finite gap");
                bool lift=g>1e-10, truth=expected>1e-10;
                if(c<.9 || c>1.1){
                    fp+=lift&&!truth; fn+=!lift&&truth;
                    ming=min(ming,g);maxg=max(maxg,g);
                }else if(c==1) tie+=lift!=truth;
                else near+=lift!=truth;
            }
            o.thresholds<<id<<','<<a.cells<<','<<1000*a.diam<<','<<a.m<<','<<a.deg<<','
                <<(mean?"mean":"point")<<','<<testName[t]<<','<<name[m]<<','<<ref<<','<<v<<','
                <<fp+fn<<','<<near<<','<<fp<<','<<fn<<','<<tie<<','<<1e9*ming<<','<<1e9*maxg<<'\n';
        }
    }
}

State original(const Frame& a,State s,V drive){
    VF p=flt(s.x),v=flt(s.v);
    float X[10]={p.x,p.y,p.z,v.x,v.y,v.z,float(a.diam),.06f};
    float force[4]={},overlap=0,path=0,lift=0,size=float(a.diam);
    float g[2]={float(drive.x),float(drive.y)};
    int k=0;
    // One point only. Reset counters each step, measure externally. No side wall.
    frozen::grains(X,dataF,accF,bedF,nullptr,g,&k,float(dt),float(a.dx),1.e4f,1,
                   force,&overlap,&path,&lift,nullptr,&size,0);
    check(overlap==0,"original state bounds");
    return {{X[0],X[1],X[2]},{X[3],X[4],X[5]}};
}
void paths(Output& o,const Frame& a,int id){
    V xy={a.t.x/a.n.z,a.t.y/a.n.z,0};
    for(int test:{1,-1,0,2,3}){
        if(!a.m && test!=0) continue;
        if(a.m && test==0) continue;
        Field f=abs(test)==1?Climb:Still;
        if(test==2){
            fillPatch(a,Push,false,true);
            copy_n(dataF,3*TOT,accF);
        }
        if(test!=-1 && test!=3) fillPatch(a,f,false,true);
        V drive=abs(test)==1?xy*(5.2*test):V{};
        V press=test>=2?a.n*20:V{};
        int count=test==3?140:(test==2?20:500);
        const char* label=test==3?"longRelease":(test==2?"release":(test==1?"up":(test==-1?"down":"rest")));
        for(Method m:{Exact,Replay,Damp,Col,NT,DW,ExactOld,Original}){
            // Exact extended release independently exercises the event counters.
            if(test==3 && m!=Exact) continue;
            bool old=m==ExactOld || m==Original;
            State s{a.p,{}};
            if(old) s.x.z=a.b0+a.diam/(2*a.dx);
            V start=s.x;
            double ming=a.gap(start),maxg=ming,travel=0,minv=0,maxv=0;
            int detached=0,gt5=0,legacy5=0;
            for(int i=0;i<count;++i){
                V before=s.x;
                if(m==Original) s=original(a,s,drive);
                else{
                    V u=m>=Exact?a.field(f,s.x):sample(m,s.x);
                    V pressure=(test==2 && m<Exact)?sample(m,s.x,true,accF):press;
                    s=step(a,s,u,drive,pressure,old);
                }
                check(s.x.x>2 && s.x.y>2 && s.x.x<W-3 && s.x.y<W-3 &&
                      s.x.z>2 && s.x.z<Z-4,"trajectory bounds");
                double g=a.gap(s.x), vn=s.v.dot(a.n);
                travel+=a.dx*hypot(s.x.x-before.x,s.x.y-before.y);
                ming=min(ming,g);maxg=max(maxg,g);
                detached+=g>1e-8;gt5+=g>.005;
                legacy5+=(s.x.z-a.bed(s.x.x,s.x.y))*a.dx-a.diam/2>.005;
                minv=min(minv,vn);maxv=max(maxv,vn);
            }
            V dis=(s.x-start)*(a.dx*1000);
            o.paths<<id<<','<<a.cells<<','<<1000*a.diam<<','<<a.m<<','<<a.deg<<','<<label<<','
                <<name[m]<<','<<count*dt<<','<<start.z*a.dx*1000<<','<<s.x.z*a.dx*1000<<','
                <<dis.z<<','<<dis.dot(a.t)<<','<<dis.dot(a.b)<<','<<travel*1000<<','
                <<ming*1e6<<','<<maxg*1e6<<','<<dt*detached<<','<<dt*gt5<<','<<dt*legacy5
                <<','<<minv<<','<<maxv<<'\n';
            if(!old) check(ming>=-1.e-10,"sphere penetration");
            if(test==3) check(gt5>0 && detached==count,"true release missed");
            if(test==2 && (m==Exact || (m>=Col && m<=DW)))
                check(detached==count,"short pressure release missed");
            if(test==1 && m==Exact)
                check(dis.z>1 && dis.dot(a.t)>1 && detached==0,"uphill control");
            if(test==-1 && m==Exact)
                check(dis.z<0 && dis.dot(a.t)<0 && detached==0,"downhill control");
        }
        if(test==2) fill_n(accF,3*TOT,0.f);
    }
}

void check_probe(Output& o){
    ifstream in("probe.csv");
    string line;
    check(bool(getline(in,line)),"missing probe");
    double maxu=0,maxv=0,maxgap=0;
    int rows=0;
    while(getline(in,line)){
        int n; double c,analytic,linear,read,v0,v1,um;
        check(sscanf(line.c_str(),"%d,%lf,%lf,%lf,%lf,%lf,%lf,%lf",
                     &n,&c,&analytic,&linear,&read,&v0,&v1,&um)==8,"probe format");
        Frame a(n,1,0,0,{.5,.5,0});
        float dx=.083f/n, r=.0005f;
        a.dx=dx; a.b0=2; a.p.z=2+r/dx;
        fill_n(bedF,T,2.f);
        for(int d=0;d<3;d++) for(int k=0;k<6;k++)
          for(int i=38;i<=43;i++) for(int j=38;j<=43;j++){
            float s=d==0?i-41.f:j-41.f;
            dataF[d*TOT+k*T+j*W+i]=k<2?0.f:(d==2?float(c)*(k-2)*dx*(k-2)*dx:
                                     -float(c)*s*dx*(k-1.5f)*dx);
          }
        State s=original(a,{a.p,{}},{});
        double point=c*sq(.0005),uv=sample(Replay,a.p).z;
        double interp=frozen::sample(dataF,2,a.p.x,a.p.y,a.p.z);
        double vr=max(0.,trial(.001,{},{0,0,point},{},{}).z);
        // Archived printf multiplies two floats before converting to micrometres.
        double gap=float(s.x.z-a.p.z)*dx*1e6;
        maxu=max({maxu,abs(uv-read),abs(interp-linear),abs(point-analytic)});
        maxv=max({maxv,abs(s.v.z-v1),abs(vr-v0)});
        maxgap=max(maxgap,abs(gap-um));
        check((s.v.z>0)==(v1>0) && (vr>0)==(v0>0),"probe contact");
        ++rows;
    }
    check(rows==20,"missing probe rows");
    o.control("probe_velocity_ms",maxu,5e-8);
    o.control("probe_step_ms",maxv,5e-9);
    o.control("probe_gap_um",maxgap,2e-6);
}
double reaction[3*TOT];
float wrong[3*TOT];
void feedback(Output& o,const Frame& a){
    fillPatch(a,Mixed);
    for(Method m:{Col,NT,DW}){
        V u=sample64(m,a.p),v0={.031,-.052,.008};
        V vs=trial(a.diam,v0,u,{},{});
        double D=drag(a.diam,(u-v0).length());
        double mass=rho*4*pi/3*pow(.5*a.diam/a.dx,3); // unit full fluid cell
        V J=(vs-u)*(mass*dt*D);
        V grain=(vs-v0+V{0,0,grav}*dt)*mass;
        V share={},sum={};
        fill_n(reaction,3*TOT,0.);
        check(wall::transfer<true>(gridD,a.p,rule(m),J,reaction,&share),"scatter");
        double power=0,broken=0;
        fill_n(wrong,3*TOT,0.f);
        for(int d=0;d<3;d++){
            double damp=d==2?1:min(1.,2*(a.p.z-a.b0));
            frozen::deposit(wrong,d,a.p.x,a.p.y,max(a.b0+.5,a.p.z),component(J,d)*damp);
            for(int i=36;i<45;i++) for(int j=36;j<45;j++) for(int k=16;k<29;k++){
                int f=d*TOT+k*T+j*W+i;
                sum=sum+unit(d)*reaction[f];
                power+=reaction[f]*dataD[f];
                broken+=wrong[f]*dataD[f];
                if(reaction[f]){
                    int l=i+j*W;
                    check(d==2?k>bedD[l]:k>=max(bedD[l],bedD[l-(d?W:1)]),
                          "scatter on masked or partial face");
                }
            }
        }
        double norm=J.length()*u.length();
        string tag=name[m];
        o.control(tag+"_balance_rel",(grain+sum+share).length()/J.length(),1e-12);
        o.control(tag+"_work_rel",abs(power-J.dot(u))/norm,1e-12);
        double defect=abs(broken-J.dot(u))/norm;
        o.controls<<tag<<"_broken_work_rel,"<<defect<<",>0.001\n";
        check(defect>.001,"old scatter did not fail");
        check(share.length()>1e-6*J.length(),"wall reaction lost");
    }
    // Invalid last donor must not leave a partial update.
    fill_n(reaction,3*TOT,0.);
    int l=(int(a.p.x)+1)+W*(int(a.p.y)+1);
    double save=bedD[l];bedD[l]=Z+3;
    V share={},u={1,1,1};
    check(!wall::transfer<true>(gridD,a.p,wall::Normal,u,reaction,&share),"dry donor accepted");
    check(all_of(reaction,reaction+3*TOT,[](double v){return v==0;}),"partial write");
    bedD[l]=save;
    check(!wall::transfer<false>(gridD,{.25,3,7},wall::Column,u),"edge accepted");
    check(!wall::transfer<false>(gridD,a.p+V{0,0,2},wall::Column,u),"far field accepted");
}
void blindness(Output& o){
    Frame a(40,.5*83/40,0,0,{.25,.125,0});
    fillPatch(a,Hidden);
    double maximum=0;
    for(int d=0;d<3;d++)for(int k=16;k<29;k++)for(int j=36;j<45;j++)for(int i=36;i<45;i++)
        maximum=max(maximum,abs(dataD[d*TOT+k*T+j*W+i]));
    o.control("hidden_max_face_ms",maximum,0);
    V u=a.field(Hidden,a.p);
    State lifted=step(a,{a.p,{}},u,{},{},false);
    double gap=a.gap(lifted.x);
    check(gap>1e-8 && abs(u.z-.15)<1e-12,"hidden lift control");
    o.controls<<"hidden_true_gap_um,"<<gap*1e6<<",>0.01\n";
    for(Method m:methods){
        V measured=sample(m,a.p);
        check(measured.length()==0 && abs(a.gap(step(a,{a.p,{}},measured,{},{},false).x))<1e-12,
             "hidden field is resolvable");
    }
}
int main(int argc,char** argv){
    check(argc==2,"pass dev or held");
    string label=argv[1];
    bool held=label=="held";
    check(held || label=="dev","bad split");
    Output o(label);
    check_probe(o);
    feedback(o,Frame(32,1,.5,45,{.25,.125,.25}));
    blindness(o);
    vector<int> grids=held?vector<int>{28,44,68}:vector<int>{32,40};
    vector<double> sizes=held?vector<double>{.74,1.34}:vector<double>{1};
    vector<double> slopes=held?vector<double>{0,.31,.56}:vector<double>{0,.5};
    vector<double> angles=held?vector<double>{7,31,63,97,-31}:vector<double>{0,45,90};
    int id=0;
    V phase;
    while(cin>>phase.x>>phase.y>>phase.z){
        for(int n:grids)for(double mm:sizes)for(double m:slopes)for(double angle:angles){
            Frame a(n,mm,m,angle,phase);
            for(bool mean:{false,true}){
                array<Basis,6> bank{};
                samples(o,a,phase,id,mean,bank);
                onset(o,a,id,mean,bank);
            }
            // Use each phase with one angle, cycling across angles, for longer paths.
            if(angle==angles[id%angles.size()]) paths(o,a,id);
        }
        ++id;
    }
    check(id==(held?8:3),"wrong phase count");
    o.controls<<"phases,"<<id<<",="<<id<<"\n";
    o.controls.close();o.samples.close();o.thresholds.close();o.paths.close();
    cout<<label<<" controls passed, "<<id<<" phases"<<endl;
}
