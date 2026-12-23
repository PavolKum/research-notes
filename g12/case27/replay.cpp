// Independent enumeration of 25 omitted rows. C++20 with assertions enabled.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
using Job=array<int,24>;
using Lines=array<U,4>;
using Time=chrono::steady_clock;
const auto start=Time::now();
double seconds(){return chrono::duration<double>(Time::now()-start).count();}
void require(bool ok,const char* reason){
    if(!ok){cerr<<"INCOMPLETE "<<reason<<endl; exit(2);}
}
U visits=0;
void tick(){
    if(!(++visits & ((1u<<19)-1)))require(seconds()<86,"wall clock");
}
struct V {
    U x=0; I a=0,b=0,t=0; // 54 bits, mod4 low and high, 16 two-plane ternary coordinates
    V operator+(V v)const{
        I l=t&65535,h=t>>16,m=v.t&65535,n=v.t>>16;
        I s=(l^m)&~(h|n), r=(h^n)&~(l|m);
        return {x^v.x,a^v.a,b^v.b^(a&v.a), (s|(h&n))|((r|(l&m))<<16)};
    }
    V operator-()const{return {x,a,b^a,rotl(t,16)};}
    V operator-(V v)const{return *this+(-v);}
    bool operator==(const V&)const=default;
    U key()const{
        // Collisions create extra candidates. Full label equality is checked on output.
        U u=x+U(a)*0xf31c5cfa5bad43f1ULL+U(b)*0x9e3779b97f4a7c15ULL+U(t)*0x632be59bd9b4e019ULL;
        u^=u>>33; u*=0xc4ceb9fe1a85ec53ULL;
        return u^(u>>32);
    }
};
V row[214],total;
vector<int> cls[64];
vector<Job> jobs;
U C[33][33];
int cid[214];
void load(string path){
    ifstream f(path+"/core.txt");
    int n;
    for(int i=0;i<24*17;i++) f>>n;
    for(int i=0;i<214;i++){
        V &v=row[i];
        f>>cid[i]>>v.x;
        assert(0<=cid[i]&&cid[i]<24);
        cls[cid[i]].push_back(i);
        for(int j=0;j<16;j++){
            f>>n; assert(0<=n&&n<=2);
            if(n) v.t|=I(1)<<(16*(n-1)+j);
        }
        for(int j=0;j<8;j++) f>>n;
        f>>v.a>>v.b;
        assert(f&&v.x<(1ULL<<54)&&v.a<(1u<<22)&&v.b<(1u<<22));
        total=total+v;
    }
    for(int i=0;i<24;i++){
        auto &v=cls[i];
        stable_sort(v.begin(),v.end(),[](int a,int b){return row[a].x<row[b].x;});
        if(v.size()==32){
            cls[24+i].assign(v.begin(),v.begin()+15);
            cls[40+i].assign(v.begin()+15,v.end());
        }
    }
    for(int i=0;i<=32;i++){
        C[i][0]=1;
        for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    ifstream g(path+"/p2.jobs");
    int z,k,u;
    g>>n>>z>>k>>u;
    assert(g&&n==84713&&z==1&&k==1&&u==0);
    jobs.resize(n);
    for(auto &j:jobs){
        g>>z; assert(!z);
        for(int &a:j)g>>a;
        assert(g);
    }
}
// Coordinates after factoring out a subgroup. Eliminate all order-four
// pivots first, then binary components, then residual order-two pivots.
// The resulting map is additive, allowing projected labels to be added.
struct Quotient {
    V odd[22]{},bin[54]{},tern[16]{};
    I tail[22]{};
    I oddmask=0,tailmask=0,tmask=0;
    U bmask=0;
    static I ternbits(V v){return (v.t|(v.t>>16))&65535;}
    V reduceOdd(V v)const{
        while(I m=v.a&oddmask){
            int i=countr_zero(m);
            v=v-odd[i];
        }
        while(I m=v.b&oddmask)v.b^=odd[countr_zero(m)].a;
        return v;
    }
    V reduceX(V v)const{
        while(U m=v.x&bmask){
            const auto &p=bin[countr_zero(m)];
            v.x^=p.x; v.b^=p.b;
        }
        return v;
    }
    V reduce3(V v)const{
        while(I m=ternbits(v)&tmask){
            int i=countr_zero(m);
            v=(v.t>>i&1)?v-tern[i]:v+tern[i];
        }
        return v;
    }
    V operator()(V v)const{
        v=reduce3(reduceX(reduceOdd(v)));
        // If a remaining generator is 2*h, express all coordinates
        // h_j=1 relative to its pivot i and encode pivot parity as 2*v_i.
        I pending=tailmask&(v.a|v.b);
        while(pending){
            int i=countr_zero(pending);
            I keep=v.a&(1u<<i), h=tail[i];
            if(v.b>>i&1)v.b^=h;
            if(keep){v.b^=h&~v.a; v.a^=h; v.b|=keep;}
            pending=tailmask&(v.a|v.b)&(~1u<<i);
        }
        return v;
    }
    void add(vector<V> const& diff){
        V rest[214]; int n=0;
        for(auto g:diff){
            V t=reduce3({0,0,0,g.t});
            if(I m=ternbits(t)){
                int i=countr_zero(m);
                tern[i]=(t.t>>i&1)?t:-t;
                tmask|=1u<<i;
            }
            g.t=0;
            V v=reduceOdd(g);
            if(v.a){
                int i=countr_zero(v.a);
                odd[i]=(v.b>>i&1)?-v:v;
                oddmask|=1u<<i;
            }else rest[n++]=v;
        }
        for(int j=0;j<n;j++){
            V v=reduceX(reduceOdd(rest[j]));
            if(v.x){
                int i=countr_zero(v.x);
                bin[i]=v; bmask|=U(1)<<i;
            }else{
                while(v.b){
                    int i=countr_zero(v.b);
                    if(!tail[i]){tail[i]=v.b;tailmask|=1u<<i;break;}
                    v.b^=tail[i];
                }
            }
        }
    }
    double logSize()const{
        return 2*popcount(oddmask)+popcount(bmask)+popcount(tailmask)+log2(3.0)*popcount(tmask);
    }
};
#include <functional>
#include <memory>
struct Block{
    int c,r;
    U lo,len;
    Block(int c_,int r_):c(c_),r(r_),lo(0),len(C[cls[c].size()][r]){assert(len);}
};
struct Node{
    double size=1,work=1,emit=1;
    U width=1;
    int left=0;
};
unordered_map<U,double> rank_cache;
struct Slot {V raw; U rank; I tag; int link;};
static_assert(sizeof(Slot)<=40);
int held=0,peak=0;
struct Table{
    static constexpr int page=16384;
    vector<unique_ptr<Slot[]>> pages;
    vector<int> heads;
    int used=0;
    explicit Table(int scale){
        int n=128;
        while(n<scale&&n<(1<<22))n*=2;
        heads.assign(n,-1);
        held+=n/2; peak=max(peak,held);
    }
    void insert(V raw,U id,U key){
        if(used%page==0){
            held+=page*5;
            peak=max(held,peak);
            require(held<68000000,"memory");
            pages.emplace_back(new Slot[page]);
        }
        int &h=heads[key&(heads.size()-1)];
        (*this)[used]={raw,id,I(key>>32),h};
        h=used++;
    }
    Slot& operator[](int i){return pages[i/page][i%page];}
    ~Table(){held-=int(pages.size())*page*5+int(heads.size())/2;}
};
int current=-1;
int slice=0,nslices=1;
U found=0,leaves=0,partitions=0;
ofstream supports;
bool dry=false;
using Callback=function<void(V,V,U)>;
struct Solver {
    vector<Block> blocks;
    vector<Node> nodes;
    int all=0;
    V want;
    Lines fixed{};
    V base[32]{};
    double estimated=0;
    vector<V> diffs(int mask)const{
        vector<V> res;
        res.reserve(214);
        for(;mask;mask&=mask-1){
            auto &o=cls[blocks[countr_zero(unsigned(mask))].c];
            for(int j=1;j<int(o.size());j++)res.push_back(row[o[j]]-row[o.front()]);
        }
        return res;
    }
    V residue(int mask)const{
        V t=want;
        for(int m=all^mask;m;m&=m-1)t=t-base[countr_zero(unsigned(m))];
        return t;
    }
    double weight(int mask)const{
        U k=0;
        for(int m=mask;m;m&=m-1)k|=U(1)<<blocks[countr_zero(unsigned(m))].c;
        auto it=rank_cache.find(k);
        if(it!=rank_cache.end())return it->second;
        Quotient q;
        q.add(diffs(mask));
        double w=q.logSize();
        if(rank_cache.size()<600000)rank_cache[k]=w;
        return w;
    }
    double plan(double fullrank){
        nodes.clear();nodes.resize(all+1);
        for(int m=1;m<=all;m++){
            auto &v=nodes[m];
            auto &p=nodes[m&(m-1)];
            U k=blocks[countr_zero(unsigned(m))].len;
            v.size=p.size*k;
            v.width=(p.width&&p.width<=numeric_limits<U>::max()/k)?p.width*k:0;
            v.work=v.emit=v.size;
            if(m!=all&&v.size<5000)continue;
            double out=v.size*exp2(weight(all^m)-fullrank);
            if(m!=all&&out>v.size*.2)continue;
            for(int a=(m-1)&m;a;a=(a-1)&m){
                int b=m^a;
                auto &l=nodes[a],&r=nodes[b];
                if(l.emit>r.emit||!l.width||!r.width)continue;
                double cost=(l.work+r.work)+1.4*l.emit+0.4*r.emit+2*out+200;
                if(l.emit>3000000)cost*=1+(l.emit/5500000);
                if(cost<v.work){v.work=cost;v.emit=out;v.left=a;}
            }
        }
        return nodes[all].work;
    }
    void explain(int m,int d=0){
        auto &v=nodes[m];
        cerr<<string(2*d,' ')<<m<<" charge "<<v.work<<" raw "<<v.size<<" estimate "<<v.emit<<" components";
        for(int i=m;i;i&=i-1){auto b=blocks[countr_zero(unsigned(i))];cerr<<" "<<b.c<<"x"<<b.r;}
        cerr<<endl;
        if(v.left){explain(v.left,d+1);explain(v.left^m,d+1);}
    }
    static void mark(Lines &s,int i){
        U bit=U(1)<<(i%64);
        assert(!(s[i/64]&bit)); s[i/64]|=bit;
    }
    void decode(int m,U id,Lines &s)const{
        auto &v=nodes[m];
        assert(v.width&&id<v.width);
        if(v.left){
            U w=nodes[v.left].width;
            decode(v.left,id%w,s); decode(m^v.left,id/w,s);
            return;
        }
        for(;m;m&=m-1){
            auto &b=blocks[countr_zero(unsigned(m))];
            auto &rows=cls[b.c];
            U rank=id%b.len+b.lo;id/=b.len;
            // Colexicographic order. The largest chosen index j has C(j,r)
            // preceding combinations without it.
            int j=int(rows.size())-1;
            for(int r=b.r;r;r--){
                while(j>=r&&C[j][r]>rank)j--;
                assert(j>=r-1); rank-=C[j][r];mark(s,rows[j--]);
            }
            assert(!rank);
        }
        assert(!id);
    }
    void accept(const Lines &s){
        V z;
        Job counts{};
        for(int i=0;i<214;i++)if((s[i/64]>>(i%64))&1){
            z=z+row[i];counts[cid[i]]++;
        }
        assert(counts==jobs[current]&&z==total);
        found++;
        for(U w:s)supports<<w<<' ';
        supports<<'\n';
        assert(supports);
    }
    // A flat product chooses the highest numbered remaining class first,
    // descending to its largest selected index before smaller ones.
    struct Flat{
        Solver &owner;
        const Callback &emit;
        V image[214];
        U id=0;
        void each(int mask,V raw,V img){
            if(!mask){tick(); emit(raw,img,id++); return;}
            int d=bit_width(unsigned(mask))-1;
            auto &b=owner.blocks[d];
            auto &rows=cls[b.c];
            combinations(mask^(1<<d),rows,int(rows.size()),b.r,b.lo,b.lo+b.len,raw,img);
        }
        void combinations(int mask,const vector<int>& rows,int n,int r,U low,U high,V raw,V img){
            if(!r){assert(!low&&high==1);each(mask,raw,img);return;}
            for(int j=r-1;j<n&&C[j][r]<high;j++){
                if(C[j+1][r]<=low)continue;
                int x=rows[j];
                combinations(mask,rows,j,r-1,max(low,C[j][r])-C[j][r],min(high,C[j+1][r])-C[j][r],raw+row[x],img+image[x]);
            }
        }
    };
    bool screen(){
        // A cheap necessary test of small pieces before a large join.
        for(int m=1;m<all;m++){
            if(nodes[m].size>80000||nodes[m].size<2)continue;
            if(nodes[m].size*exp2(weight(all^m)-estimated)>1000)continue;
            auto d=diffs(all^m);
            Quotient q;q.add(d);
            for(V g:d)assert(q(g)==V{});
            V target=q(residue(m));
            struct Hit{};
            Callback test=[&](V,V image,U){if(image==target)throw Hit{};};
            Flat f{*this,test,{}};
            for(int k=m;k;k&=k-1){
                auto c=blocks[countr_zero(unsigned(k))].c;
                for(int i:cls[c]) f.image[i]=q(row[i]);
            }
            try{f.each(m,{},{});}catch(Hit&){continue;}
            assert(f.id==nodes[m].width);
            return false;
        }
        return true;
    }
    void walk(int m,const Quotient &project,const Callback &emit){
        auto &v=nodes[m];
        if(!v.left){
            Flat f{*this,emit,{}};
            for(int k=m;k;k&=k-1){
                auto c=blocks[countr_zero(unsigned(k))].c;
                for(int i:cls[c]) f.image[i]=project(row[i]);
            }
            f.each(m,{},{});
            assert(v.width&&f.id==v.width);
            return;
        }
        Quotient q;
        auto diff=diffs(all^m);
        q.add(diff);
        for(V g:diff)assert(q(g)==V{});
        V target=q(residue(m));
        int a=v.left,b=m^a;
        int cap=(m==all?7200000:3100000);
        const auto scale=int(min(nodes[a].emit*1.6,double(cap)));
        U first=0;
        for(;;){
            Table table(scale);
            U used=0;
            struct Stop{};
            bool end=true;
            try {
                walk(a,q,[&](V raw,V img,U id){
                    if(used++<first)return;
                    if(table.used==cap)throw Stop{};
                    table.insert(raw,id,img.key());
                });
            }catch(Stop&){end=false;}
            if(!table.used)return;
            vector<V> images;
            if(m!=all&&table.used<=1200000&&v.emit>0.5*(table.used+nodes[b].emit)){
                images.reserve(table.used);
                for(int i=0;i<table.used;i++)images.push_back(project(table[i].raw));
            }
            walk(b,q,[&](V raw,V img,U id){
                U key=(target-img).key();
                int j=table.heads[key&(table.heads.size()-1)];
                V part;
                bool computed=false;
                for(;j>=0;j=table[j].link){
                    const Slot &s=table[j];
                    if(s.tag!=I(key>>32))continue;
                    tick();
                    V value=s.raw+raw;
                    if(m==all){
                        if(value!=want) continue;
                        Lines support=fixed;
                        decode(a,s.rank,support); decode(b,id,support);
                        accept(support);
                    }else{
                        assert(v.width&&id<nodes[b].width);
                        if(images.empty())emit(value,project(value),s.rank+nodes[a].width*id);
                        else{
                            if(!computed){part=project(raw);computed=true;}
                            emit(value,images[j]+part,s.rank+nodes[a].width*id);
                        }
                    }
                }
            });
            if(end)return;
            first+=table.used;
        }
    }
};
bool eligible(Solver& s){
    s.all=(1<<s.blocks.size())-1;
    for(int j=0;j<int(s.blocks.size());j++){
        auto &b=s.blocks[j];
        s.base[j]={};
        for(int i=0;i<b.r;i++)s.base[j]=s.base[j]+row[cls[b.c][i]];
    }
    Quotient q;
    auto d=s.diffs(s.all);q.add(d);
    for(auto g:d)assert(q(g)==V{});
    if(q(s.residue(0))!=V{})return false;
    s.estimated=q.logSize();
    return true;
}
double unitCost=0;
void run(Solver& s){
    if(!eligible(s))return;
    if(current==70696){
        auto it=find_if(s.blocks.begin(),s.blocks.end(),[](auto b){return b.c==7;});
        assert(it!=s.blocks.end()&&it->len==35960);
        it->lo=it->len*slice/nslices;
        it->len=it->len*(slice+1)/nslices-it->lo;
        assert(it->len);
    }
    partitions++;
    if(s.all==0){
        if(!dry)s.accept(s.fixed);
        return;
    }
    auto cost=s.plan(s.estimated);
    if(cost>2e7&&!s.screen())return;
    unitCost+=cost;
#ifdef DEBUGPLAN
    s.explain(s.all);
#endif
    if(!dry)s.walk(s.all,Quotient{},[&](V raw,V,U id){
        if(raw!=s.want)return;
        auto support=s.fixed;s.decode(s.all,id,support);s.accept(support);
    });
}
void split(Solver& s){
    for(int j=0;j<int(s.blocks.size());j++){
        auto b=s.blocks[j];
        if(b.len<=2000000)continue;
        int c=b.c;
        assert(c<24&&cls[c].size()==32);
        auto saved=s.blocks;
        for(int left=max(0,b.r-17);left<=min(15,b.r);left++){
            s.blocks=saved;
            s.blocks.erase(s.blocks.begin()+j);
            if(left)s.blocks.emplace_back(c+24,left);
            if(left<b.r)s.blocks.emplace_back(c+40,b.r-left);
            split(s);
        }
        s.blocks=saved;
        return;
    }
    run(s);
}
int main(int argc,char **argv){
    require(argc==5||argc==7,"arguments: inputs first end outfile|plan [slice slices]");
    load(argv[1]);
    int first=stoi(argv[2]),last=stoi(argv[3]);
    dry=string(argv[4])=="plan";
    if(!dry)supports.open(argv[4]);
    if(argc==7){slice=stoi(argv[5]);nslices=stoi(argv[6]);}
    assert(0<=first&&first<last&&last<=84713&&0<=slice&&slice<nslices&&nslices<=35960);
    assert(nslices==1||(first==70696&&last==70697));
    U active=0,passed=0;
    for(current=first;current<last;current++){
        require(seconds()<86,"end of profile");
        assert(held==0);
        auto old=found;
        unitCost=0;
        Solver s;
        s.want=total;
        for(int c=0;c<24;c++){
            int n=jobs[current][c];
            assert(0<=n&&n<=int(cls[c].size()));
            if(!n)continue;
            if(n==int(cls[c].size())){
                for(int i:cls[c]){Solver::mark(s.fixed,i);s.want=s.want-row[i];}
            }else s.blocks.emplace_back(c,n);
        }
        assert(s.blocks.size()<20);
        if(!eligible(s))continue;
        active++;
        passed++;
        split(s);
        if(unitCost>1e7||old!=found||dry)
            cout<<current<<" "<<unitCost<<" "<<found-old<<" "<<visits<<" "<<seconds()<<endl;
    }
    if(!dry){supports.close();assert(supports);}
    cout<<(dry?"PLAN ":"DONE ")<<first<<" "<<last<<" "<<slice<<" "<<nslices
        <<" active "<<active<<" searched "<<passed<<" subproblems "<<partitions
        <<" sets "<<found<<" visits "<<visits<<" peak_table_bytes "<<peak*8
        <<" seconds "<<seconds()<<endl;
}
