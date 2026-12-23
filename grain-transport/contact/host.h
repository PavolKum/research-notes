#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numbers>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

void require(bool ok, const string &what) {
    if(!ok) throw runtime_error(what);
}
ofstream table(const string &name, const string &header) {
    ofstream s;
    s.exceptions(ios::badbit | ios::failbit);
    s.open(name,ios::binary);
    s<<setprecision(12)<<header<<'\n';
    return s;
}
template<class A, class... B> void row(ostream &s, A a, B... b) {
    s<<a;
    ((s<<','<<b),...);
    s<<'\n';
}

constexpr int W=12, Z=18, T=W*W, TOT=T*Z;
constexpr float mid=(W-1)*.5f;
constexpr int RESTSTEPS=0, CONTACT=1;
constexpr float BED_SCALE=0;
constexpr double gravity=9.81, density=1.59, wet=gravity*(1-1/density);
constexpr double tol_um=.005;
#define F float
#define __device__
#define __global__
struct Index {int x;};
Index blockIdx{0},threadIdx{0},blockDim{1};
float rsqrtf(float x){return 1.f/sqrtf(x);}
void atomicAdd(float *p,float value){*p+=value;}
#include "grain.inc"
#include "stencil.h"
struct Trace {
    Stencil st;
    array<float,3> fluid, acceleration, provisional;
    float drag;
    double margin() const {return acceleration[2]+double(drag)*fluid[2];}
};
#include "diagnostic.inc"
#undef F
#undef __device__
#undef __global__

using Faces = array<float,3*TOT>;
struct Grid {
    Faces U{}, A{};
    array<float,T> B{};
};
struct Particle {
    array<float,10> q{};
    float overlap=0, path=0, lift=0;
    void start(Grid &g, float x, float y, float diameter, float dx,
               float vx=0, float vy=0, float vz=0) {
        q={x,y,bed(g.B.data(),x,y)+.5f*diameter/dx,vx,vy,vz,diameter,.06f,0,0};
    }
    double gap_um(Grid &g,float dx) const {
        return (q[2]-(bed(g.B.data(),q[0],q[1])+.5f*q[6]/dx))*dx*1.e6;
    }
};
constexpr Method methods[]={Present,Damped,Reconstructed};
size_t parity_calls=0;

// The unmodified kernel is authoritative. Execute the instrumented copy from
// the same initial state and demand bit equality on every original invocation.
Trace step(Method m, Grid &g, Particle &p, float dt, float dx, Faces *reaction=nullptr,
           bool first=true, array<float,4> forces={}) {
    require(p.q[0]>=2 && p.q[0]<W-3 && p.q[1]>=2 && p.q[1]<W-3 &&
            p.q[2]>=1 && p.q[2]<Z-2, "left local input stencil");
    int tick=first?0:1;  // uniform size and drive, only first call resets the counters
    float sizes[]={p.q[6],p.q[6]}, zero[4]={};
    float feedback=reaction?1:0;
    Trace info{};
    auto instrument=[&](Particle &v, float *r){
        diagnostic_grains(m,info,v.q.data(),g.U.data(),g.A.data(),g.B.data(),nullptr,zero,&tick,
            dt,dx,.0415f/dx,1,forces.data(),&v.overlap,&v.path,&v.lift,r,sizes,feedback);
    };
    if(m==Present) {
        Particle copy=p;
        Faces scratch;
        if(reaction) scratch=*reaction;
        grains(p.q.data(),g.U.data(),g.A.data(),g.B.data(),nullptr,zero,&tick,dt,dx,
               .0415f/dx,1,forces.data(),&p.overlap,&p.path,&p.lift,
               reaction?reaction->data():nullptr,sizes,feedback);
        instrument(copy,reaction?scratch.data():nullptr);
        static_assert(sizeof(Particle)==13*sizeof(float));
        require(!memcmp(&copy,&p,sizeof(p)), "kernel/trace state mismatch");
        require(!reaction || !memcmp(reaction->data(),scratch.data(),sizeof(scratch)),
                "kernel/trace feedback mismatch");
        ++parity_calls;
    } else instrument(p,reaction?reaction->data():nullptr);
    require(p.overlap<.25 && p.q[0]>=1 && p.q[0]<W-2 && p.q[1]>=1 && p.q[1]<W-2 &&
            isfinite(info.drag) && isfinite(p.q[8]) && isfinite(p.q[9]), "invalid grain");
    return info;
}

double drag_law(double speed, double diam) {
    return 18.e-6/(density*diam*diam)*(1+.15*pow(speed*diam*1.e6,.687));
}
double onset(double diameter, double slip, double down=wet) {
    double lo=0,hi=1;
    require(down>0 && drag_law(hypot(hi,slip),diameter)*hi>down,"reference bracket");
    for(int k=0;k<64;++k) {
        double w=(lo+hi)*.5;
        if(drag_law(hypot(w,slip),diameter)*w>down) hi=w;
        else lo=w;
    }
    return (lo+hi)*.5;
}
double predicted_gap(double diameter, double dt, double slip, double w, double down=wet) {
    const double d=drag_law(hypot(slip,w),diameter);
    return 1e6*dt*dt*max(0.,d*w-down)/(1+dt*d);
}
