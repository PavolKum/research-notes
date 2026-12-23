// Only grid state reaches this code. z coordinates are in cells.
// A read equals weight * sample(field,component,x,y,z_read). The remaining
// weight corresponds to a stationary wall. Use this same map for scattering.
enum Method { Present, Damped, Reconstructed };
const char *method_name[] = {"present","damped","reconstructed"};
struct Stencil { float zt, wt, zn, wn; };

bool horizontal_patch(const float *B, float x, float y) {
    const int c=int(x)+W*int(y);
    for(int j=-1;j<=2;++j) for(int i=-1;i<=2;++i)
        if(B[c+i+j*W]!=B[c]) return false;
    return true;
}

double infer_power(double h1, double v1, double v2, double v3) {
    // The ratio of consecutive differences of 1/v cancels the scale and
    // intercept. For h^-p the corresponding ratio increases with p.
    if(v3==v2) return 2;
    const double observed=((v2-v1)*v3)/((v3-v2)*v1);
    auto ratio=[&](double p) {
        return (pow((h1+1)/h1,p)-1)/(1-pow((h1+1)/(h1+2),p));
    };
    if(observed<=ratio(1)) return 1;
    if(observed>=ratio(2)) return 2;
    double lo=1, hi=2;
    for(int k=0;k<20;++k) {
        double mid=(lo+hi)*0.5;
        if(ratio(mid)<observed) lo=mid;
        else hi=mid;
    }
    return (lo+hi)*0.5;
}

Stencil choose_stencil(Method method, float *U, float *B, float x, float y,
                       float z, float floor, float Zs, float damp) {
    Stencil st{Zs,damp,Zs,1.f};
    if(method==Present) return st;
    if(method==Damped) { st.wn=damp; return st; }
    if(!horizontal_patch(B,x,y)) return st;
    const int k=int(floor);
    const double h=max(0.,double(z)-floor), h1=k+1.-floor;
    // The side-face average of a linear shear lives at the wet centroid.
    const double a=.5*h1, b=h1+.5;
    st.zt=k+.5f;
    st.wt=1;
    if(h<=a) st.wt=float(h/a);
    else if(h<b) st.zt+=float((h-a)/(b-a));
    else st.zt=z;
    st.zn=z;
    if(h>=h1+1) return st;
    // Safe fallback for nonmonotone data, plateaus, sign changes and zeros.
    if(h<=h1) {
        st.zn=k+1;
        st.wn=float(h/h1);
    }
    if(h==0) return st;
    double v1=sample(U,2,x,y,k+1);
    double v2=sample(U,2,x,y,k+2);
    double v3=sample(U,2,x,y,k+3);
    if(v1<0) { v1=-v1; v2=-v2; v3=-v3; }
    if(!(v1>0 && v2>v1 && v3>=v2)) return st;
    const double p=infer_power(h1,v1,v2,v3);
    const double den=1.-pow(h1/(h1+1),p);
    if(h<=h1) {
        // Bound the weight between a pure power and saturation.
        const double slope=min(1.,(1.-v1/v2)/den);
        st.wn=float(1./(1.+slope*(pow(h1/h,p)-1.)));
    } else {
        const double t=clamp((1.-pow(h1/h,p))/den,0.,1.);
        // Harmonic interpolation converted into a convex grid stencil.
        const double fraction=(t*v1)/((1-t)*v2+t*v1);
        st.zn=float(k+1+fraction);
    }
    return st;
}
