// Separate C++20 reader for the S1 comparison exclusion trees.
// Dependencies: GCC or Clang with a 128-bit integer type, and zlib.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <zlib.h>
using namespace std;
using Bits=unsigned;
using Key=__uint128_t;
using Rows=array<uint16_t,15>;
static uint64_t visits,unique_states,references;
static void check(bool b){ if(!b) throw runtime_error("invalid proof"); }
static unsigned take(Bits &s){
    unsigned x=countr_zero(s);
    s &= s-1;
    return x;
}

struct Poset {
    Bits live;
    int rank;
    Rows pred{},succ{};
    void cut(Bits low,Bits high){
        live &= ~(low|high);
        rank-=popcount(low);
        check(1<=rank && rank<=popcount(live));
        for(Bits t=live;t;){
            int i=take(t);
            pred[i]&=live;
            succ[i]&=live;
        }
    }
    void simplify(){
        Bits lo=0,hi=0;
        for(Bits t=live;t;){
            int i=take(t);
            if(popcount(pred[i])>=rank) hi|=1u<<i;
            if(popcount(succ[i])>popcount(live)-rank) lo|=1u<<i;
        }
        check(!(lo&hi));
        if(lo|hi)cut(lo,hi);
    }
    void compare(int i,int j){
        // After adding i<j, every successor of j gains all predecessors of i.
        Bits down=pred[i]|(1u<<i), up=succ[j]|(1u<<j);
        for(Bits x=up;x;) pred[take(x)]|=down;
        for(Bits x=down;x;) succ[take(x)]|=up;
        simplify();
    }
    // Same ordering convention for citations, independent bit layout.
    // Store an entire triangle, never a probabilistic digest of an order.
    Key identity()const{
        unsigned degree[15]{},order[16]{},n=0;
        for(Bits s=live;s;){
            int i=take(s);
            degree[i]=16*popcount(pred[i])+popcount(succ[i]);
        }
        for(Bits s=live;s;){
            int i=take(s);
            unsigned tie=0;
            for(Bits d=pred[i];d;)tie+=0xa843u*degree[take(d)];
            for(Bits u=succ[i];u;)tie+=0x1d75u*degree[take(u)];
            order[n++]=(degree[i]<<20)|((tie&65535u)<<4)|i;
        }
        check(n<=15);
        for(unsigned j=n;j<16;j++)order[j]=~0u;
        sort(order,order+16);
        Key code=(n<<4)|rank;
        Bits seen=0,index[15]{};
        for(unsigned r=0;r<n;r++){
            int i=order[r]&15;
            check(!(pred[i]&~seen));
            Bits row=0;
            for(Bits d=pred[i];d;)row|=index[take(d)];
            code=(code<<r)|row;
            seen|=1u<<i;
            index[i]=1u<<r;
        }
        // Fixed high tag prevents confusion between triangles of different sizes.
        return code | (Key(n)<<113);
    }
};

struct Cache {
    vector<Key> table;
    explicit Cache(int bits):table(size_t(1)<<bits){}
    void use(const Poset&p,int budget,bool citation){
        Key id=p.identity();
        uint64_t h=uint64_t(id)+0x517cc1b727220a95ULL*uint64_t(id>>64);
        h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;
        h=(h^(h>>27))*0x94d049bb133111ebULL;
        size_t slot=(h^(h>>31))&(table.size()-1);
        while(table[slot] && (table[slot]>>6)!=id) slot=(slot+1)&(table.size()-1);
        Key &v=table[slot];
        if(citation){
            check(v!=0 && int(v&63)>=budget);
            references++;
        }else{
            if(!v)check(++unique_states<table.size());
            v=(id<<6)|max(int(v&63),budget);
        }
    }
};

// Each ideal is enumerated by choosing the first available minimum in it.
// An earlier skipped minimum is permanently ineligible but still contributes
// to the number of potential winners at the leaf.
static void weigh(const Rows &pred,const Rows &succ,Bits left,Bits minima,
                  Bits eligible,int need,int64_t &budget){
    if(!need){
        check(minima!=0);
        budget-=int64_t(1)<<(popcount(minima)-1);
        return;
    }
    while(eligible && budget>=0){
        int i=take(eligible);
        Bits next=left^(1u<<i),added=0;
        for(Bits t=succ[i]&next;t;){
            int j=take(t);
            if(!(pred[j]&next))added|=1u<<j;
        }
        weigh(pred,succ,next,(minima&next)|added,eligible|added,need-1,budget);
    }
}

struct Reader {
    gzFile stream;
    Cache cache;
    Reader(const char*file,int bits):stream(gzopen(file,"rb")),cache(bits){
        check(stream && !gzdirect(stream));
    }
    ~Reader(){if(stream)gzclose(stream);}
    int byte(){int x=gzgetc(stream);check(x>=0);return x;}
    Bits word(){int a=byte();return a+256*byte();}
    bool prove(const Poset&p,int r){
        ++visits;
        int op=byte(),n=popcount(p.live);
        if(!op)return false;
        check(r>=0 && n>=2 && p.rank>=1 && p.rank<=n);
        if(op==1){
            check(n>(1<<r) || ((p.rank==1||p.rank==n) && r<n-1));
            return true;
        }
        if(op==2){cache.use(p,r,true);return true;}
        if(op==3||op==4){
            const Rows &a=op==3?p.pred:p.succ,&b=op==3?p.succ:p.pred;
            Bits minima=0;
            for(Bits t=p.live;t;){int i=take(t);if(!a[i])minima|=1u<<i;}
            int64_t quota=int64_t(1)<<r;
            weigh(a,b,p.live,minima,minima,op==3?p.rank-1:n-p.rank,quota);
            check(quota<0);
        }else{
            check(op==5 && r>0);
            if(!children(p,r))return false;
        }
        cache.use(p,r,false);
        return true;
    }
    bool children(const Poset&p,int r){
        bool pinned=false;
        Rows denied{};
        while(true){
            unsigned op=byte();
            if(op==254)return false;
            if(op==255)break;
            Poset q=p;
            if(op==240){
                Bits lo=word(),hi=word();
                check((lo|hi) && !(lo&hi) && !((lo|hi)&~p.live));
                for(Bits t=lo;t;)check(!p.pred[take(t)]);
                for(Bits t=hi;t;)check(!p.succ[take(t)]);
                q.cut(lo,hi);q.simplify();
                if(prove(q,r))pinned=true;
            }else{
                unsigned x=op/16,y=op%16;
                check(x!=y && (p.live&(1u<<x)) && (p.live&(1u<<y)));
                check(!((p.pred[x]|p.succ[x])&(1u<<y)));
                q.compare(x,y);
                if(prove(q,r-1)){
                    Bits hi=p.succ[y]|(1u<<y);
                    for(Bits t=p.pred[x]|(1u<<x);t;)denied[take(t)]|=hi;
                }
            }
        }
        if(pinned)return true;
        // Collapse true twins, then explicitly visit each incomparable pair.
        unsigned rep[15]{};
        for(Bits t=p.live;t;){
            unsigned i=take(t);
            rep[i]=i;
            for(unsigned j=0;j<i;j++)if((p.live&(1u<<j)) &&
                p.pred[i]==p.pred[j] && p.succ[i]==p.succ[j]){rep[i]=j;break;}
            for(Bits s=p.live&((1u<<i)-1)&~(p.pred[i]|p.succ[i]);s;){
                unsigned j=take(s),a=rep[i],b=rep[j];
                if(a==b)a=i;
                check((denied[a]&(1u<<b)) || (denied[b]&(1u<<a)));
            }
        }
        return true;
    }
};

int main(int argc,char**argv){
    try{
        check(argc==6);
        int n=stoi(argv[1]),k=stoi(argv[2]),r=stoi(argv[3]),bits=stoi(argv[4]);
        check(n>=2 && n<=15 && k>=1 && k<=n && r>=0 && r<=29 && bits>=8 && bits<=25);
        Reader input(argv[5],bits);
        for(int x:{83,49,n,k,r})check(input.byte()==x);
        check(input.prove(Poset{(1u<<n)-1,k},r));
        int error=Z_OK;
        check(gzgetc(input.stream)==-1 && gzeof(input.stream));
        gzerror(input.stream,&error);
        check(error==Z_OK);
        cout<<"PASS "<<n<<" "<<k<<" "<<r<<" nodes="<<visits<<" states="<<unique_states<<" citations="<<references<<endl;
    }catch(const exception &e){
        cerr<<"REJECTED at node "<<visits<<": "<<e.what()<<endl;
        return 1;
    }
}
