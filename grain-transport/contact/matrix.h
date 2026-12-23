#pragma once
#include "field.h"

struct Level {string label; double value;};
vector<Level> read_levels(){
    ifstream f("levels.csv");
    string s;
    getline(f,s);
    vector<Level> result;
    while(getline(f,s)){
        replace(s.begin(),s.end(),',',' ');
        istringstream in(s);
        Level a;
        require(bool(in>>a.label>>a.value),"bad level");
        result.push_back(a);
    }
    require(result.size()==13,"missing levels");
    return result;
}

double measured_threshold(Grid &g, const Case &c, Method m, bool by_gap) {
    // Change the physical centre amplitude. Regenerate the whole velocity
    // stencil, including lateral convergence, at every bisection evaluation.
    const double scale=shape(c,c.r());
    auto leaves=[&](double centre) {
        manufacture(g,c,centre/scale);
        Particle p=c.initial(g);
        Trace t=step(m,g,p,c.dt,c.dx());
        return by_gap ? p.gap_um(g,c.dx())>tol_um : t.margin()>0;
    };
    double lo=0, hi=1;
    require(!leaves(lo) && leaves(hi),"onset not bracketed in 0..1 m/s");
    for(int k=0;k<26;++k){
        double w=(lo+hi)*.5;
        if(leaves(w)) hi=w;
        else lo=w;
    }
    require(!leaves(lo) && leaves(hi),"bisection endpoint mismatch");
    return (lo+hi)*.5;
}

void matrix() {
    auto cases=read_cases();
    auto levels=read_levels();
    auto out=table("steps.csv","id,set,level,method,ref_w_mps,critical_mps,ref_gap_um,read_u_mps,read_v_mps,read_w_mps,drag_per_s,margin_mps2,vz_mps,gap_um,peak_face_w_mps,peak_face_comp_mps,flux_error_cells,ref_lift,read_lift");
    auto thresholds=table("thresholds.csv","id,method,ref_mps,force_mps,gap5nm_mps");
    auto provisional=table("provisional.csv","id,set,level,method,pre_vx_mps,pre_vy_mps,pre_vz_mps");
    size_t steps=0;
    for(const Case &c:cases) {
        Grid g;
        double critical=onset(c.diameter,c.slip());
        for(auto level:levels) {
            double w=level.label=="fixed_mps"?level.value:critical*level.value;
            double ref=predicted_gap(c.diameter,c.dt,c.slip(),w);
            if(level.label=="outer") require((ref>tol_um)==(level.value>1),"ambiguous outside band");
            manufacture(g,c,w/shape(c,c.r()));
            auto d=footprint(g,c);
            require(d.flux_cells<1e-5,"unbalanced manufactured grid");
            for(Method m:methods) {
                Particle p=c.initial(g);
                Trace t=step(m,g,p,c.dt,c.dx());
                row(provisional,c.id,level.label,level.value,method_name[m],
                    t.provisional[0],t.provisional[1],t.provisional[2]);
                double measured=p.gap_um(g,c.dx());
                require(abs(p.q[8]*c.dx()*1e6-measured)<.001,"gap accumulator mismatch");
                require(measured>=0 && (!p.lift) && (!p.overlap),"bad contact or counters");
                if(w<=0) require(!measured && !p.q[5],"negative control detached");
                row(out,c.id,level.label,level.value,method_name[m],w,critical,ref,
                    t.fluid[0],t.fluid[1],t.fluid[2],t.drag,t.margin(),p.q[5],measured,
                    d.max_w,d.max_face,d.flux_cells,int(ref>tol_um),int(measured>tol_um));
                ++steps;
            }
        }
        for(Method m:methods) {
            const double force=measured_threshold(g,c,m,false);
            const double gap=measured_threshold(g,c,m,true);
            require(gap+2e-6>=force,"detachment earlier than force onset");
            row(thresholds,c.id,method_name[m],critical,force,gap);
        }
    }
    require(steps==32760,"wrong experiment count");
    cout<<steps<<" recorded steps, "<<cases.size()*3<<" paired threshold searches\n";
}

// Post-score audit. A single bisection need not be a unique threshold when
// float rounding switches between a rational fit and the plateau fallback.
struct Crossings {
    bool was_up=false;
    int up=0, down=0, first=0, last=0;
    void add(bool current,int speed) {
        if(current && !was_up) {
            if(!up) first=speed;
            ++up;
            last=speed;
        }
        if(!current && was_up) ++down;
        was_up=current;
    }
};

void scan() {
    auto summary=table("crossings.csv","id,method,force_up,force_down,first_force_mmps,last_force_mmps,gap_up,gap_down,first_gap_mmps,last_gap_mmps");
    auto detail=table("switches.csv","id,method,ref_mmps,force_lift,gap_lift,read_mps,first_mps,second_mps,third_mps,equal_first_two");
    for(const Case &c:read_cases()) {
        Grid g;
        Crossings force[3], gap[3];
        const double scale=shape(c,c.r());
        for(int mmps=0;mmps<=1000;++mmps) {
            manufacture(g,c,(mmps*.001)/scale);
            for(Method m:methods) {
                Particle p=c.initial(g);
                Trace t=step(m,g,p,c.dt,c.dx());
                bool f=t.margin()>0, up=p.gap_um(g,c.dx())>tol_um;
                if(f!=force[m].was_up || up!=gap[m].was_up) {
                    float a=sample(g.U.data(),2,c.x,c.y,3);
                    float b=sample(g.U.data(),2,c.x,c.y,4);
                    float d=sample(g.U.data(),2,c.x,c.y,5);
                    row(detail,c.id,method_name[m],mmps,int(f),int(up),t.fluid[2],a,b,d,int(a==b));
                }
                force[m].add(f,mmps);
                gap[m].add(up,mmps);
            }
        }
        for(Method m:methods){
            const auto &f=force[m], &z=gap[m];
            require(f.was_up && z.was_up && f.first>0 && z.first>0,"scan endpoints");
            row(summary,c.id,method_name[m],f.up,f.down,f.first,f.last,z.up,z.down,z.first,z.last);
        }
    }
}
