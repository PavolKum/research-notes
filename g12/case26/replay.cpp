// Standalone second search. Different input, order and state representation.
// No constants from the primary C++ implementation except problem dimensions.
// No bit compression or packed shifts. Uses GCC std::bitset search extensions.
#include <bitset>
#include <array>
#include <algorithm>
#include <vector>
#include <map>
#include <cassert>
#include <numeric>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <chrono>
#include <string>
#ifndef NOMINMAX
#define NOMINMAX
#endif
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <psapi.h>
using namespace std;
using Line=bitset<214>;
using All=bitset<718>;
using Core=bitset<37>;
using Special=bitset<272>;
using F=bitset<126>;
using U=uint64_t;
auto start=chrono::steady_clock::now();
double now(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
size_t peak(){
    PROCESS_MEMORY_COUNTERS b{};b.cb=sizeof(b);
    assert(GetProcessMemoryInfo(GetCurrentProcess(),&b,sizeof(b)));
    return b.PeakWorkingSetSize;
}
void checktime(){
    if(now()>86||peak()>780000000){cerr<<"unfinished\n";exit(2);}
}
const int V=718;
int tag[V],name[V],cat[214],sym[8][V];
Line cover[V];Core use[V];
All ok[V],availExtra;
vector<int> abc,rare,de,def;
vector<Core> roots;
vector<vector<int>> known;
int idF[V];
void init(){
    DWORD_PTR a,b;
    assert(GetProcessAffinityMask(GetCurrentProcess(),&a,&b));
    assert(SetThreadAffinityMask(GetCurrentThread(), (a&16384)?16384:(a&-a)));
    ifstream in("independent.in");
    for(int i=0;i<V;i++){
        in>>name[i]>>tag[i];
        for(int j=0;j<7;j++){int r;in>>r;cover[i].set(r);}
        assert(cover[i].count()==7);
        if(tag[i]<3)abc.push_back(i);else def.push_back(i);
        if(tag[i]>=5){idF[i]=(int)rare.size();rare.push_back(i);}
        if(tag[i]==3||tag[i]==4)de.push_back(i);
        if(tag[i]<3||tag[i]==4)availExtra.set(i);
    }
    for(int &k:cat)in>>k;
    for(int h=0;h<8;h++)for(int &x:sym[h])in>>x;
    int n;in>>n;assert(n==54);
    for(int t=0;t<n;t++){U v;in>>v;roots.emplace_back(v);}
    for(int t=0;t<4;t++){
        int k;in>>k;
        vector<int> v(k);for(int &i:v)in>>i;
        known.push_back(v);
    }
    assert(in&&abc.size()==272&&rare.size()==126&&de.size()==320&&def.size()==446);
    for(int i=0;i<V;i++){
        int r=0;
        for(int j=0;j<214;j++)if(cat[j]<3)use[i][r++]=cover[i][j];
        assert(r==37&&use[i].count()==(tag[i]<3?3:0));
        for(int j=0;j<V;j++)if((cover[i]&cover[j]).none())ok[i].set(j);
    }
}
// Coloring branch bound on disjointness. Each color is built by repeatedly
// intersecting with the conflict set (self excluded). Keep static indices.
U nodes=0,leaves=0,hits=0,ext=0,outer=0,filtered=0;
int chosen[28];
bool selfTest=false;
All extras;
void finish(int d){
    if(d==26){
        ++hits;cout<<"candidate";
        for(int i=0;i<26;i++)cout<<" "<<name[chosen[i]];
        cout<<endl;
        ofstream save("newfull26.txt");
        for(int i=0;i<26;i++)save<<name[chosen[i]]<<" ";
        save<<endl;exit(3);
    }
}
void more(All p,int d){
    if(d==26){finish(d);return;}
    ++ext;
    while(p.count()>=size_t(26-d)){
        int j=(int)p._Find_first();p.reset(j);chosen[d]=j;
        more(p&ok[j],d+1);
    }
}
template<int W> struct Engine{
    using Bits=bitset<W>;
    Bits fail[718],dom,ds;
    int id[W],first=0;
    int d0=0,d1=26;
    void configure(vector<int> ids,int mode){
        assert(ids.size()<=W);
        if(mode==0){
            reverse(ids.begin(),ids.end());
            stable_sort(ids.begin(),ids.end(),[&](int i,int j){return (ok[i]&domAll).count()>(ok[j]&domAll).count();});
        }else if(mode==1){
            auto place=[](int j){
                for(int r=213;r>=0;r--)if(cover[j][r]&&(cat[r]==5||cat[r]==6))return r;
                return -1;
            };
            sort(ids.begin(),ids.end(),[&](int i,int j){return pair(tag[i],place(i))<pair(tag[j],place(j));});
        }else if(mode==2)reverse(ids.begin(),ids.end());
        for(int i=0;i<(int)ids.size();i++){
            int v=ids[i];id[i]=v;
            dom.set(i);if(tag[v]==3)ds.set(i);
            for(int j=0;j<V;j++)if(j!=v&&!ok[j][v])fail[j].set(i);
        }
    }
    All domAll{};
    void build(vector<int> v,int mode){
        for(int j:v)domAll.set(j);
        configure(v,mode);
    }
    void dfs(Bits p,int k,int idx,int d){
        nodes++;
        if constexpr(W==320){
            if(d==d1)p&=~ds;
            if(d+k==d0)p&=ds;
            if(d+int((p&ds).count())<d0||d+k-int((p&~ds).count())>d1)return;
        }
        if(p.count()<size_t(k))return;
        Bits need=p;
        for(int color=0;color<k-1;color++){
            if(need.none())return;
            auto same=need;
            for(size_t v=same._Find_first();v<W;v=same._Find_next(v)){
                need.reset(v);
                same&=fail[id[v]];
            }
        }
        for(size_t v=need._Find_first();v<W;v=need._Find_next(v)){
            int j=id[v];
            p.reset(v);chosen[idx]=j;
            if(k>1){dfs(p&~fail[j],k-1,idx+1,d+(tag[j]==3));continue;}
            leaves++;
            if(selfTest)continue;
            if constexpr(W==320){
                assert(idx==17&&d+(tag[j]==3)>=d0&&d+(tag[j]==3)<=d1);
                All q=extras;
                for(int i=first;i<=17;i++)q&=ok[chosen[i]];
                if(q.count()>=8)more(q,18);
            }else{
                assert(idx==25);finish(26);
            }
        }
    }
};
Engine<446> high;
Engine<320> low;
Special on[37],good[272];
int X;
U coreVisits=0;
void highDFS(Special pool,Core left,int skip,int d,bitset<446> q){
    if(!(++coreVisits%131072))checktime();
    if(d==X){
        if(!(++outer%8192))checktime();
        high.dfs(q,26-X,d,0);return;
    }
    // Choose a scarce row. Reverse the original tie order, and explore covering before skipping.
    int best=-1,n=999;
    for(size_t k=left._Find_first();k<37;k=left._Find_next(k)){
        int h=int((pool&on[k]).count());
        if(h<=n){n=h;best=int(k);}
    }
    assert(best>=0);
    auto options=pool&on[best];
    for(size_t j=options._Find_first();j<272;j=options._Find_next(j)){
        int i=abc[j];chosen[d]=i;
        highDFS(pool&good[j],left&~use[i],skip,d+1,q&~high.fail[i]);
    }
    if(skip>0)highDFS(pool&~options,left.reset(best),skip-1,d,q);
}
void startHigh(int lo,int hi,int mode){
    high.build(def,mode);
    for(int i=0;i<272;i++){
        for(int j=0;j<37;j++)if(use[abc[i]][j])on[j].set(i);
        for(int j=0;j<272;j++)good[i][j]=ok[abc[i]][abc[j]];
    }
    assert((X==9||X==10)&&0<=lo&&lo<hi&&hi<=54);
    for(int i=lo;i<hi;i++){
        auto v=roots[i];
        Special z;
        for(int j=0;j<272;j++)if((use[abc[j]]&v).none())z.set(j);
        U previous=outer;
        highDFS(z,~v,37-(int)v.count()-3*X,0,high.dom);
        cout<<i<<" abc "<<outer-previous<<" nodes "<<nodes<<" sec "<<now()<<endl;
    }
    cout<<"finished high "<<X<<" "<<lo<<" "<<hi<<" roots "<<outer<<" visits "<<coreVisits<<" nodes "<<nodes<<" sets "<<leaves<<" full "<<hits<<" sec "<<now()<<" bytes "<<peak()<<endl;
}
int wantF;U beginF,endF,allF=0,normal=0,runs=0;
F neighbors[126];
int imgF[8][126],slots[12];
map<array<int,5>,pair<int,int>> pre;
pair<int,int> limits(const array<int,5>&r){
    if(auto it=pre.find(r);it!=pre.end())return it->second;
    int mini=99,maxi=-1;
    for(int d=0;d<=5;d++)for(int a=0;a<=5;a++)for(int b=0;b<=8;b++)for(int c=0;c<=5;c++){
        if(a+b+c>8)continue;
        int e=26-wantF-d-a-b-c;
        if(a+2*b>16||a+b+3*c>16||c+d>5||3*c+e+r[2]>16)continue;
        if(2*a+e+3*d+r[0]>32||2*b+e+3*d+r[1]>32)continue;
        if(2*(e+a)+r[3]>32||2*(e+b)+r[4]>32)continue;
        mini=min(d,mini);maxi=max(d,maxi);
    }
    return pre[r]={mini,maxi};
}
void doF(){
    // Lexicographic minimum of sorted column labels, unlike numeric bitmasks in the main calculation.
    allF++;
    for(int h=0;h<8;h++){
        assert(wantF>=0&&wantF<=9);
        int a[12];
        for(int i=0;i<wantF;i++){
            a[i]=imgF[h][slots[i]];
            for(int j=i;j>0&&a[j-1]>a[j];--j)swap(a[j-1],a[j]);
        }
        if(lexicographical_compare(a,a+wantF,slots,slots+wantF))return;
    }
    U loc=normal++;
    if(loc<beginF||loc>=endF)return;
    if(!(loc%256))checktime();
    int nc[24]{};
    for(int i=0;i<wantF;i++){
        int j=chosen[i]=rare[slots[i]];
        for(size_t r=cover[j]._Find_first();r<214;r=cover[j]._Find_next(r))nc[cat[r]]++;
    }
    auto [a,b]=limits({nc[3],nc[4],nc[5],nc[7],nc[8]});
    if(b<a)return;
    ++runs;
    low.d0=a;low.d1=b;low.first=wantF;
    extras=availExtra;
    auto p=low.dom;
    for(int i=0;i<wantF;i++){p&=~low.fail[chosen[i]];extras&=ok[chosen[i]];}
    low.dfs(p,18-wantF,wantF,0);
}
void enumF(F q,int n){
    if(n==wantF){doF();return;}
    while(int(q.count())>=wantF-n){
        int i=(int)q._Find_first();q.reset(i);
        slots[n]=i;enumF(q&neighbors[i],n+1);
    }
}
void startLow(int f,U a,U b,int mode){
    assert(f<=9&&f>=0&&a<b);wantF=f;beginF=a;endF=b;
    low.build(de,mode);
    for(int i=0;i<126;i++){
        for(int j=0;j<126;j++)neighbors[i][j]=ok[rare[i]][rare[j]];
        for(int h=0;h<8;h++)imgF[h][i]=idF[sym[h][rare[i]]];
    }
    F z;z.set();enumF(z,0);assert(normal>a);
    cout<<"finished low "<<f<<" "<<a<<" "<<min(normal,b)<<" raw "<<allF<<" canonical "<<normal<<" valid "<<runs<<" nodes "<<nodes<<" sets "<<leaves<<" extra "<<ext<<" full "<<hits<<" sec "<<now()<<" bytes "<<peak()<<endl;
}
void tests(){
    selfTest=true;high.build(def,0);low.build(de,1);
    for(auto &v:known){
        auto p=high.dom;auto q=low.dom;
        vector<int> findde,finddef;int k=0,d=0;
        for(int j:v){
            if(tag[j]<3){k++;p&=~high.fail[j];}
            else finddef.push_back(j);
            if(tag[j]>=5)q&=~low.fail[j];
            if(tag[j]==3||tag[j]==4)findde.push_back(j);
            d+=tag[j]==3;
        }
        U z=leaves;
        high.dfs(p,int(finddef.size()),k,0);
        auto hwin=leaves-z;assert(hwin>0);
        bitset<320> m;
        for(int i=0;i<320;i++)if(find(findde.begin(),findde.end(),low.id[i])!=findde.end())m.set(i);
        assert((m&q)==m);
        low.d0=low.d1=d;z=leaves;
        low.dfs(q,int(findde.size()),0,0);
        assert(leaves>z);
        cout<<"control "<<v.size()<<" abc "<<k<<" def "<<finddef.size()<<" de "<<findde.size()<<" residual counts "<<hwin<<" "<<leaves-z<<endl;
    }
}
int main(int argc,char**argv){
    init();assert(argc>=2);
    string mode=argv[1];
    if(mode=="test"){tests();return 0;}
    assert(argc==6);
    int f=stoi(argv[2]),a=stoi(argv[3]),b=stoi(argv[4]),m=stoi(argv[5]);
    if(mode=="low")startLow(f,a,b,m);
    else{assert(mode=="high");X=f;startHigh(a,b,m);}
}
