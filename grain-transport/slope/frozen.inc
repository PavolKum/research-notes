__device__ F pos(F x){return fmaxf(0,x);}
__device__ F interp(F*q,F x,F y,F z,int r){
    int i=int(x)+W*int(y)+r*int(z);
    F a=x-int(x), c=y-int(y), d=z-int(z);
    F v=(1-a)*q[i]+a*q[i+1], w=(1-a)*q[i+W]+a*q[i+W+1];
    F m=(1-a)*q[i+r]+a*q[i+r+1], n=(1-a)*q[i+r+W]+a*q[i+r+W+1];
    return (1-d)*((1-c)*v+c*w)+d*((1-c)*m+c*n);
}
__device__ F sample(F*U,int d,F x,F y,F z){
    return interp(U+d*TOT,x+(d==0?.5f:0),y+(d==1?.5f:0),z-(d==2?0:.5f),T);
}
__device__ F bed(F *B,F x,F y){return interp(B,x,y,0,0);}
__device__ void deposit(F*field,int d,F x,F y,F z,F amount){
    x+=d==0?.5f:0.f;y+=d==1?.5f:0.f;z-=d==2?0.f:.5f;
    int p=d*TOT+int(x)+W*int(y)+T*int(z);
    F fx=x-int(x),fy=y-int(y),fz=z-int(z);
    for(int l=0;l<=1;l++)for(int m=0;m<=1;m++)for(int n=0;n<=1;n++)
        atomicAdd(field+p+l+m*W+n*T,amount*(l?fx:1-fx)*(m?fy:1-fy)*(n?fz:1-fz));
}
extern "C" __global__ void grains(F*X,F*U,F*acc,F*B,F*h,F*drive,int*step,F dt,F dx,F radius,int count,F*force,F*maxov,F*path,F*lift,F*reaction,F*size,F feedback){
    int a=blockIdx.x*blockDim.x+threadIdx.x;
    if(a>=count)return;
    F*q=X+a*10;
    F x=q[0],y=q[1],z=q[2],diam=q[6],mu=q[7];
    F vx=q[3],vy=q[4],vz=q[5],r=.5f*diam/dx;
    F floor=bed(B,x,y);
    F Zs=fmaxf(z,floor+.5f);
    F u=sample(U,0,x,y,Zs),v=sample(U,1,x,y,Zs),w=sample(U,2,x,y,Zs);
    // Linear unresolved wall profile, zero at the solid surface.
    F damp=fminf(1.f,pos(z-floor)*(BED_SCALE>0.f?dx/BED_SCALE:2.f));
    u*=damp;v*=damp;
    F rel=sqrtf((u-vx)*(u-vx)+(v-vy)*(v-vy)+(w-vz)*(w-vz));
    F s=1.59f;
    F drag=18.e-6f/(s*diam*diam)*(1.f+.15f*powf(rel*diam*1.e6f,.687f));
    F ax=drive[step[0]*2]+sample(acc,0,x,y,Zs)/s;
    F ay=drive[step[0]*2+1]+sample(acc,1,x,y,Zs)/s;
    F az=-9.81f*(1.f-1.f/s)+sample(acc,2,x,y,Zs)/s;
    if(CONTACT){
        ax+=force[4*a];ay+=force[4*a+1];az+=force[4*a+2];
        maxov[a]=fmaxf(maxov[a],force[4*a+3]);
        if(step[0]==RESTSTEPS)path[a]=0;
        if(step[0]>=RESTSTEPS){
            // Record horizontal path and elevated time separately from slip.
            path[a]+=dt*sqrtf(vx*vx+vy*vy);
            if(z-floor-r>.005f/dx)lift[a]+=dt;
        }
    }
    vx=(vx+dt*(ax+drag*u))/(1+dt*drag);
    vy=(vy+dt*(ay+drag*v))/(1+dt*drag);
    vz=(vz+dt*(az+drag*w))/(1+dt*drag);
    if(feedback>0){
        // Approximate lagged drag reaction distributed to the velocity stencil.
        // The unresolved fraction of wall shear is absorbed at the wall.
        F amount=feedback*dt*drag*s*4.1887902f*r*r*r;
        deposit(reaction,0,x,y,Zs,amount*damp*(vx-u));
        deposit(reaction,1,x,y,Zs,amount*damp*(vy-v));
        deposit(reaction,2,x,y,Zs,amount*(vz-w));
    }
    if(CONTACT)q[6]=size[step[0]];
    F ds=dt/dx;
    x+=ds*vx;y+=ds*vy;z+=ds*vz;
    F cx=x-(W-1)*.5f,cy=y-(W-1)*.5f;
    F R=sqrtf(cx*cx+cy*cy);
    if(R>radius-r){
        F out=pos((vx*cx+vy*cy)/R);
        vx-=out*cx/R;vy-=out*cy/R;
        x=(W-1)*.5f+cx*(radius-r)/R;y=(W-1)*.5f+cy*(radius-r)/R;
    }
    F bot=bed(B,x,y)+r;
    if(z<bot){
        F nx=bed(B,x-.5f,y)-bed(B,x+.5f,y),ny=bed(B,x,y-.5f)-bed(B,x,y+.5f);
        F inv=rsqrtf(1+nx*nx+ny*ny);
        F norm=pos(-(vx*nx+vy*ny+vz)*inv);
        vx+=nx*norm*inv;vy+=ny*norm*inv;vz+=norm*inv;
        F t=pos(1-mu*norm/(1.e-10f+sqrtf(vx*vx+vy*vy+vz*vz)));
        vx*=t;vy*=t;vz*=t;
        z=bot;
    }
    q[0]=x;q[1]=y;q[2]=z;q[3]=vx;q[4]=vy;q[5]=vz;
    if(step[0]==RESTSTEPS){q[8]=0;q[9]=0;}
    if(step[0]>=RESTSTEPS){
        q[8]=fmaxf(q[8],z-bot);
        q[9]+=dt*rel;
    }
    if(!isfinite(x+y+z+vx+vy+vz)||z>=Z-2.f||z<1.f){
        q[0]=q[1]=(W-1)*.5f;q[2]=3.f;
        maxov[a]=100.f;
    }
}
