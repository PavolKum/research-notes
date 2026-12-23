#pragma once
#include "field.h"

void probe_control() {
    // Match the supplied probe's float expressions, including its half-cell read.
    auto f=table("reprobe.csv","n,a,point_w,linear_w,solver_w,point_vz,solver_vz,clearance_um");
    for(int n:{24,32,40,48,64}) for(float a:{0.f,-30000.f,30000.f,400000.f}) {
        Grid g;
        float dx=.083f/n,r=.0005f,dt=.0005f;
        g.B.fill(2);
        for(int k=2;k<Z;++k) for(int j=0;j<W;++j) for(int i=0;i<W;++i) {
            const int p=k*T+j*W+i;
            g.U[p]=-a*(i-mid-.5f)*dx*(k-1.5f)*dx;
            g.U[TOT+p]=-a*(j-mid-.5f)*dx*(k-1.5f)*dx;
            g.U[2*TOT+p]=a*(k-2)*dx*(k-2)*dx;
        }
        Particle p;
        p.start(g,mid,mid,2*r,dx);
        float point=a*r*r,linear=sample(g.U.data(),2,mid,mid,p.q[2]);
        float drag=18.e-6f/(1.59f*p.q[6]*p.q[6])*(1+.15f*powf(abs(point)*p.q[6]*1e6f,.687f));
        float ref=max(0.f,dt*(drag*point-9.81f*(1-1/1.59f))/(1+dt*drag));
        Trace t=step(Present,g,p,dt,dx);
        require(abs(linear-a*r*dx)<1e-5 && abs(t.fluid[2]-a*dx*dx/2)<1e-5,"probe sample");
        require((ref>0)==(a==400000) && (p.q[5]>0)==(a==400000 || (a==30000 && n<=32)),
                "probe sign");
        row(f,n,a,point,linear,t.fluid[2],ref,p.q[5],p.q[8]*dx*1e6);
    }
}

void alias_pair() {
    auto out=table("indistinguishable.csv","profile,method,n,phase,diam_mm,first_height_mm,first_w_mps,critical_mps,ref_w_mps,read_w_mps,ref_gap_um,measured_gap_um,ref_lift,read_lift,max_flux_error_cells");
    Case c;
    c.n=58; c.phase=.25; c.diameter=c.length=.75*c.dx();
    double wc=onset(c.diameter,0);
    Grid base;
    array<Particle,3> outputs;
    for(const string &profile: {string("low"),string("high")}) {
        const bool low=profile=="low";
        c.profile=profile;
        Grid g;
        manufacture(g,c,2*wc,Z-3);
        if(low) base=g;
        else require(base.B==g.B && base.A==g.A &&
                     !memcmp(base.U.data(),g.U.data(),sizeof(g.U)),"distinguishable grid");
        auto d=footprint(g,c);
        double w=2*wc*shape(c,c.r()), ref=predicted_gap(c.diameter,c.dt,0,w);
        require(abs(w/wc-(low?.8:1.2))<1e-12 && (ref>tol_um)!=low &&
                2*wc<.2 && d.flux_cells<1e-7,"bad indistinguishability witness");
        for(Method m:methods){
            Particle p=c.initial(g);
            Trace t=step(m,g,p,c.dt,c.dx());
            if(low) outputs[m]=p;
            else require(!memcmp(&outputs[m],&p,sizeof(p)),"sampler leaked profile");
            double gap=p.gap_um(g,c.dx());
            row(out,profile,method_name[m],c.n,c.phase,c.diameter*1000,c.length*1000,
                2*wc,wc,w,t.fluid[2],ref,gap,int(ref>tol_um),int(gap>tol_um),d.flux_cells);
        }
    }
}

void force_checks() {
    auto out=table("forces.csv","name,method,phase,ref_w_mps,read_w_mps,ref_pressure_mps2,sampled_pressure_mps2,neighbour_mps2,ref_gap_um,measured_gap_um,ref_lift,read_lift");
    struct ForceTest {const char *name; double speed,pressure,other; bool linear_pressure;};
    const double limit=gravity*(density-1);
    const ForceTest tests[]={
        {"still",0,0,0,false}, {"down",-.13,0,0,false}, {"up",.13,0,0,false},
        {"p_uniform",0,1.2*limit,0,false}, {"p_reverse",0,-1.2*limit,0,false},
        {"p_linear_low",0,.8*limit,0,true}, {"p_linear_high",0,1.2*limit,0,true},
        {"up_cancel",.13,-50,0,false}, {"neighbour_plus",0,0,5,false},
        {"neighbour_minus",0,0,-5,false}, {"assisted",.04,.85*limit,0,false}
    };
    for(double phase:{0.,.35,.72}) for(auto test:tests) {
        Case c; c.profile="linear"; c.phase=phase;
        Grid g;
        manufacture(g,c,test.speed/c.r());
        for(int k=3;k<Z;k++){
            double h=(k-2-phase)*c.dx();
            float a=float(test.pressure*(test.linear_pressure?h/c.r():1));
            fill_n(g.A.data()+2*TOT+k*T,T,a);
        }
        double ref=predicted_gap(c.diameter,c.dt,0,test.speed,wet-test.pressure/density-test.other);
        float pressure_read=0;
        for(Method m:methods) {
            Particle p=c.initial(g);
            float pressure=sample(g.A.data(),2,p.q[0],p.q[1],
                                  max(p.q[2],bed(g.B.data(),p.q[0],p.q[1])+.5f));
            Trace t=step(m,g,p,c.dt,c.dx(),nullptr,true,{0,0,float(test.other),0});
            double gap=p.gap_um(g,c.dx());
            require(abs(t.acceleration[2]-(-wet+pressure/density+test.other))<1e-5,
                    "pressure scaling");
            if(m==Present) pressure_read=pressure;
            else require(pressure==pressure_read,"acceleration changed with velocity stencil");
            if(test.pressure==0 || (test.pressure<0 && !test.speed))
                require((gap>tol_um)==(ref>tol_um),"force control failed");
            row(out,test.name,method_name[m],phase,test.speed,t.fluid[2],test.pressure,
                pressure,test.other,ref,gap,int(ref>tol_um),int(gap>tol_um));
        }
    }
}

void feedback_check() {
    auto out=table("feedback.csv","phase,method,component,grain_to_medium_Ns,grid_Ns,wall_Ns,blocked_Ns,work_grid_J,work_target_J,wrong_scatter_residual_J");
    for(double phase:{0.,.17,.64,.96}) for(Method m:methods) {
        Grid g;
        Case c;
        c.phase=phase; c.x+=.21; c.y-=.13;
        c.profile="exp2"; c.length=.0014;
        c.ux=.062; c.uy=-.034; c.vx=-.016; c.vy=.02;
        manufacture(g,c,.105/shape(c,c.r()));
        Particle p=c.initial(g), disabled=p;
        Faces increments{}, wrong{};
        const float h=p.q[2], x=p.q[0], y=p.q[1];
        const float zs=max(h,bed(g.B.data(),x,y)+.5f);
        Trace t=step(m,g,p,c.dt,c.dx(),&increments);
        step(m,g,disabled,c.dt,c.dx());
        require(!memcmp(&p,&disabled,sizeof(p)),"feedback altered this step");
        double cell_mass=1000*pow(c.dx(),3), mass=1590*numbers::pi*pow(c.diameter,3)/6;
        for(int d=0;d<3;++d) {
            double weight=d<2?t.st.wt:t.st.wn;
            double target=c.dt*mass*t.drag*(t.provisional[d]-t.fluid[d]);
            // Mutant: scatter the full impulse at the old sample height,
            // ignoring all wall weights. The power test must detect this.
            deposit(wrong.data(),d,x,y,zs,float(target/cell_mass));
            double impulse=0,work=0,mutant=0,blocked=0;
            for(int j=0;j<TOT;++j) {
                int a=d*TOT+j, k=j/T;
                double amount=cell_mass*increments[a];
                impulse+=amount;
                work+=amount*g.U[a];
                mutant+=cell_mass*wrong[a]*g.U[a];
                if((d==2?k:k+1)<=g.B[j%T]) blocked+=amount;
            }
            double expected=target*t.fluid[d];
            require(abs(impulse-weight*target)<2e-6*abs(target)+1e-18 &&
                    abs(work-expected)<3e-6*abs(expected)+1e-18,"scatter adjoint failure");
            if(m==Reconstructed) require(!blocked,"reconstruction deposited in solid");
            row(out,phase,method_name[m],d,target,impulse,(1-weight)*target,blocked,
                work,expected,mutant-expected);
        }
    }
}

struct Motion {
    double dt,dx,x0,z0,b0;
    double gap=0, peak_z=0, detached=0, elevated=0, end_z=0, end_b=0, x_end=0;
    Motion(Grid &g, const Particle &p, const Case &c):dt(c.dt),dx(c.dx()),
        x0(p.q[0]),z0(p.q[2]),b0(bed(g.B.data(),p.q[0],p.q[1])) {}
    void advance(Grid &g, Particle &p, Method m,int index) {
        if(p.gap_um(g,dx)>5000) elevated+=dt; // pre-step convention
        step(m,g,p,dt,dx,nullptr,index==0);
        double now=p.gap_um(g,dx);
        if(now>tol_um) detached+=dt;
        gap=max(gap,now);
        end_z=p.q[2];
        peak_z=max(peak_z,end_z);
        end_b=bed(g.B.data(),p.q[0],p.q[1]);
        x_end=p.q[0];
        require(abs(p.lift-elevated)<2.e-6,"elevated-time counter");
        require(abs(p.q[8]*dx*1.e6-gap)<.01,"peak counter");
    }
    void report(ostream &out,const Particle &p,Method m,const string &label,
                int direction, double gradient, double expected_mm, int count) const {
        const double mm=dx*1000;
        row(out,label,method_name[m],direction,gradient,count*dt,(x_end-x0)*mm,
            expected_mm,p.path*1000,(z0-2)*mm,(peak_z-2)*mm,(end_z-2)*mm,
            (end_z-z0)*mm,(end_b-b0)*mm,gap,detached,p.lift);
    }
};

void trajectories() {
    auto out=table("motion.csv","test,method,direction,shear_per_s,seconds,net_x_mm,ref_x_mm,pre_step_path_mm,start_z_mm,peak_z_mm,end_z_mm,delta_z_mm,bed_rise_mm,peak_gap_um,detached_s,over5mm_s");
    for(Method m:methods) for(int direction:{-1,0,1}){
        Case c; c.profile="exp2"; c.phase=.25; c.length=.0003;
        Grid g;
        manufacture(g,c,direction*.4,Z-3);
        Particle p=c.initial(g);
        Motion obs(g,p,c);
        for(int i=0;i<1000;++i){
            if(i==120) g.U.fill(0);
            obs.advance(g,p,m,i);
        }
        require((obs.gap>5000)==(direction>0) && (p.lift>0)==(direction>0) &&
                (obs.detached>0)==(direction>0) && p.gap_um(g,c.dx())==0,
                "60 ms pulse or return to contact");
        obs.report(out,p,m,"pulse",direction,0,0,1000);
    }
    // Exact 1D reference for an initially uphill tangent velocity, constant
    // shear at the grain centre and Coulomb friction. No separation is possible
    // in the analytic wall-parallel field. Keep the original bed projection.
    for(Method m:methods) for(double s:{0.,.20}) for(int direction:{-1,1})
        for(double gamma:{0.,140.,320.}) {
            Case c; Grid g;
            const double b=2.375, slope=s*direction, speed=.065;
            for(int j=0;j<W;++j) for(int i=0;i<W;++i) {
                int l=i+W*j;
                double centre=b+slope*(i-mid), other=centre-slope;
                g.B[l]=float(centre);
                for(int k=1;k<Z;++k) {
                    int p=l+T*k;
                    const double low=max({double(k),centre,other});
                    if(low<k+1) {
                        double h=(.5*(low+k+1)-.5*(centre+other))*c.dx();
                        g.U[p]=float(direction*gamma*h);
                    }
                    g.U[2*TOT+p]=float(s*gamma*max(0.,k-centre)*c.dx());
                }
            }
            Particle p;
            p.start(g,mid,mid,c.diameter,c.dx(),direction*speed,0,s*speed);
            Motion obs(g,p,c);
            double v=speed,x=0;
            for(int i=0;i<32;++i) {
                double u=gamma*c.r();
                double drag=drag_law(abs(u-v)*sqrt(1+s*s),c.diameter);
                // The raw kernel advects before projecting and applying friction.
                double provisional=(v+c.dt*drag*u)/(1+c.dt*drag);
                x+=provisional*c.dt;
                v=provisional-c.dt*wet*(s+.06)/((1+s*s)*(1+c.dt*drag));
                require(v>0,"slope reference reversed");
                obs.advance(g,p,m,i);
            }
            if(!gamma || !s) require(!obs.detached,"pure slide lifted");
            if(!gamma || (!s && m==Reconstructed))
                require(abs(direction*(obs.x_end-obs.x0)*c.dx()-x)<2e-8,"slide reference");
            if(s && !gamma) require(obs.end_z>obs.z0 && obs.end_b>obs.b0,"missing climb");
            obs.report(out,p,m,s?"slope":"flat",direction,gamma,direction*x*1e3,32);
        }
}
