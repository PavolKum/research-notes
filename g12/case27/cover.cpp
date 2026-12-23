// Branch solely on occupied lines. Real columns are checked directly for overlap.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using LineMask=array<uint64_t,4>;
constexpr int n=214;
using Clock=chrono::steady_clock;
const auto started=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-started).count();}
uint64_t nodes=0;
array<vector<LineMask>,n> through;
vector<int> order;
bool has(const LineMask &x,int i){return (x[i/64]>>(i%64))&1;}
int sizeOf(const LineMask &x){
    return popcount(x[0])+popcount(x[1])+popcount(x[2])+popcount(x[3]);
}
LineMask unite(LineMask x,const LineMask &y){
    for(int k=0;k<4;k++)x[k]|=y[k];
    return x;
}
bool clash(const LineMask &x,const LineMask &y){
    return ((x[0]&y[0])|(x[1]&y[1])|(x[2]&y[2])|(x[3]&y[3]))!=0;
}
LineMask add(LineMask x,int i){
    assert(i>=0&&i<n&&!has(x,i));
    x[i/64]|=uint64_t(1)<<(i%64);
    return x;
}
void insertColumn(LineMask c){
    assert(sizeOf(c)==7);
    for(int i=0;i<n;i++)if(has(c,i)) through[i].push_back(c);
}
bool solve(LineMask occupied){
    if(!(++nodes&65535)&&sec()>87){cerr<<"incomplete cover: time limit"<<endl;exit(2);}
    int selected=-1;
    unsigned least=9999;
    for(int i:order){
        if(has(occupied,i))continue;
        unsigned available=0;
        for(auto const& col:through[i]){
            if(!clash(occupied,col)&&++available>=least)break;
        }
        if(!available)return false;
        if(available<least){
            least=available;
            selected=i;
            if(available==1)break;
        }
    }
    if(selected<0){assert(sizeOf(occupied)==n);return true;}
    for(auto const& col:through[selected])
        if(!clash(occupied,col)&&solve(unite(occupied,col)))return true;
    return false;
}
LineMask read(ifstream &f,int k){
    LineMask x{};
    for(int j=0;j<k;j++){int i;f>>i;assert(f);x=add(x,i);}
    return x;
}
void positives(string path,int count){
    ifstream f(path);int m;f>>m;assert(f&&m==count);
    for(int i=0;i<m;i++){
        int k;f>>k;assert(f&&0<=k&&k<=n&&(n-k)%7==0);
        auto h=read(f,k);
        assert(solve(h));
        if(k==39&&count==3){
            auto original=through;
            LineMask a{},b{},newholes{};
            for(int j=0;j<n;j++)if(has(h,j)){
                if(sizeOf(a)<7)a=add(a,j);
                else if(sizeOf(b)<7)b=add(b,j);
                else newholes=add(newholes,j);
            }
            insertColumn(a);insertColumn(b);
            assert(sizeOf(newholes)==25&&solve(newholes));
            int u=0;
            while(has(newholes,u))++u;
            for(auto &cols:through)
                erase_if(cols,[&](const LineMask &c){return has(c,u);});
            assert(!solve(newholes));
            through=original;
            cout<<"artificial 27-cover accepted, uncovered-row variant rejected"<<endl;
        }
    }
    cout<<"real positive controls "<<count<<" accepted"<<endl;
}
int main(int argc,char **argv){
    assert(argc==2||argc==4);
    string path=argv[1];
    ifstream f(path+"/union27.rows");
    int rows,m;
    f>>rows>>m;assert(f&&rows==n&&m==718);
    for(int j=0;j<m;j++){int id;f>>id;insertColumn(read(f,7));}
    for(int i=0;i<n;i++)order.push_back(i);
    stable_sort(order.begin(),order.end(),[](int a,int b){return through[a].size()<through[b].size();});
    positives(path+"/testsets.txt",3);
    positives(path+"/deep.sets",120);
    nodes=0;
    ifstream target(path+"/complete.sets");int k;target>>k;assert(target&&k==41879);
    int lo=argc==4?stoi(argv[2]):0,hi=argc==4?stoi(argv[3]):k;
    assert(0<=lo&&lo<hi&&hi<=k);
    for(int j=0;j<hi;j++){
        int holes;target>>holes;assert(target&&holes==25);
        auto h=read(target,holes);
        if(j>=lo&&solve(h)){cerr<<"cover found at "<<j<<endl;return 3;}
        if(j>=lo&&!((j+1)%10000))cout<<"through "<<j+1<<" nodes "<<nodes<<" sec "<<sec()<<endl;
    }
    cout<<"DONE "<<lo<<" "<<hi<<" covers 0 nodes "<<nodes<<" seconds "<<sec()<<endl;
}
