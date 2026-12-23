// Verifier only. No move selection, numerical table, or solver state file.
using System;
using System.IO;
using System.IO.Compression;
using System.Diagnostics;
using System.Numerics;
using System.Runtime.CompilerServices;
using static System.Numerics.BitOperations;
unsafe static class Check {
    struct Row {public uint down,up;}
    struct Memo { public ulong first,last; }
    static Memo[] proofs;
    static int hashMask;
    static long stored,steps,cited,inequalities,pins,exhausted;
    const ulong Data=(1UL<<49)-1;
    static readonly byte[] chunk=new byte[1<<17];
    static int start,end;
    static GZipStream file;
    static Stopwatch watch=Stopwatch.StartNew();
    static byte Read(){
        if(start==end){start=0;end=file.Read(chunk,0,chunk.Length);if(end==0)throw new EndOfStreamException();}
        return chunk[start++];
    }
    static void Require(bool good){
        if(!good)throw new InvalidDataException("bad proof at node "+steps);
    }
    // Normalize only for memoization. Vertices are ordered by predecessor
    // count, successor count, a tie score and label. Store all predecessor
    // relations in a triangular bit array, plus n and k. No fingerprint hits.
    static void Memorize(uint live,int k,int r,Row* P,bool cite){
        int n=PopCount(live);
        uint* code=stackalloc uint[16]; uint* order=stackalloc uint[16];
        uint* map=stackalloc uint[16];
        for(uint a=live;a!=0;a &= a-1){
            int i=TrailingZeroCount(a);
            code[i]=(uint)(16*PopCount(P[i].down)+PopCount(P[i].up));
        }
        int tail=0;
        for(uint a=live;a!=0;a &= a-1){
            int i=TrailingZeroCount(a);
            uint ds=0,us=0;
            for(uint b=P[i].down;b!=0;b &= b-1)ds+=code[TrailingZeroCount(b)];
            for(uint b=P[i].up;b!=0;b &= b-1)us+=code[TrailingZeroCount(b)];
            uint s=(code[i]<<20)+((ds*0xa843+us*0x1d75)&65535)*16+(uint)i;
            int j=tail++;
            while(j>0 && s<order[j-1]){order[j]=order[j-1];j--;}
            order[j]=s;
        }
        ulong a1=0,b1=(ulong)(16*n+k)<<41;
        for(int i=0;i<n;i++){
            int v=(int)order[i]&15;
            map[v]=1u<<i;
            uint rel=0;
            for(uint t=P[v].down;t!=0;t&=t-1)rel |=map[TrailingZeroCount(t)];
            // v is above precisely the indicated earlier vertices.
            int offset=i*(i-1)/2;
            if(i<=11){
                a1|=(ulong)rel<<offset;
                if(i==11)b1|=rel>>9;
            }else b1|=(ulong)rel<<(offset-64);
        }
        ulong h=(a1^RotateLeft(b1,33))*0xa24baed4963ee407UL;
        h=(h^(h>>27))*0x9fb21c651e98df25UL;
        int p=(int)(h^(h>>32))&hashMask;
        while(true){
            ref Memo item=ref proofs[p];
            if(item.last==0){
                Require(!cite);
                item.first=a1;item.last=b1|((ulong)r<<49);
                if(++stored>=proofs.Length-1)throw new InvalidDataException("full checker table");
                return;
            }
            if(item.first==a1 && (item.last&Data)==b1){
                int limit=(int)(item.last>>49);
                if(cite)Require(limit>=r);
                else if(r>limit)item.last=b1|((ulong)r<<49);
                return;
            }
            p=(p+1)&hashMask;
        }
    }

    // Different enumeration of the weighted leaf lower bound. Choose a
    // minimal key. Include it or exclude its entire remaining upper cone.
    // In the latter branch it alone contributes one permanent minimum.
    static int Leaves(Row* P,bool dual,uint rest,uint roots,int want,int fixedMin,int cap){
        if(want==0)return 1<<(fixedMin+PopCount(roots)-1);
        if(PopCount(rest)<want)return 0;
        int i=TrailingZeroCount(roots);
        uint key=1u<<i;
        uint successors=rest & (dual?P[i].down:P[i].up);
        roots &= ~key;rest &= ~key;
        int total=Leaves(P,dual,rest&~successors,roots,want,fixedMin+1,cap);
        if(total>cap)return total;
        for(uint t=successors;t!=0;t&=t-1){
            int w=TrailingZeroCount(t);
            uint needs=dual?P[w].up:P[w].down;
            if((needs&rest)==0)roots|=1u<<w;
        }
        return total+Leaves(P,dual,rest,roots,want-1,fixedMin,cap-total);
    }
    static bool Bound(Row* P,uint live,int k,int r,bool dual){
        uint roots=0;
        for(uint t=live;t!=0;t&=t-1){
            int i=TrailingZeroCount(t);
            if((dual?P[i].up:P[i].down)==0)roots|=1u<<i;
        }
        int q=dual?PopCount(live)-k:k-1;
        return Leaves(P,dual,live,roots,q,0,1<<r)>(1<<r);
    }
    static uint Reduce(Row* P,uint live,ref int k){
        uint small=0,big=0;
        int n=PopCount(live);
        for(uint a=live;a!=0;a&=a-1){
            int i=TrailingZeroCount(a);
            if(PopCount(P[i].down)>=k)big |=1u<<i;
            if(PopCount(P[i].up)>n-k)small |=1u<<i;
        }
        if((small|big)==0)return live;
        uint remain=live&~(small|big);
        k-=PopCount(small);
        Require(k>=1 && k<=PopCount(remain));
        for(uint a=remain;a!=0;a&=a-1){
            int i=TrailingZeroCount(a);
            P[i].down &=remain;P[i].up &=remain;
        }
        return remain;
    }
    static void CheckPairs(Row* P,uint live,uint* covered){
        // Compare one representative of each unordered pair of twin
        // classes. For repeated labels in a class also demand the within-
        // class comparison. Stricter than necessary if there are 3+ twins.
        uint reps=0;
        for(uint a=live;a!=0;a&=a-1){
            int x=TrailingZeroCount(a);
            int eq=-1;
            for(uint t=reps;t!=0;t&=t-1){
                int y=TrailingZeroCount(t);
                if(P[x].down==P[y].down && P[x].up==P[y].up){eq=y;break;}
            }
            if(eq>=0)Require(((covered[x]>>eq|covered[eq]>>x)&1)!=0);
            else{
                for(uint t=reps&~(P[x].down|P[x].up|covered[x]);t!=0;t&=t-1){
                    int y=TrailingZeroCount(t);
                    Require((covered[y]&(1u<<x))!=0);
                }
                reps|=1u<<x;
            }
        }
    }
    [SkipLocalsInit]
    static bool Split(Row* P,uint live,int k,int r){
        uint* covered=stackalloc uint[16];new Span<uint>(covered,16).Clear();
        Row* Q=stackalloc Row[16];
        bool pinned=false;
        while(true){
            int a=Read();
            if(a==254)return false;
            if(a==255){
                if(!pinned)CheckPairs(P,live,covered);
                return true;
            }
            int q=k;
            if(a==240){
                uint lo=(uint)(Read()+256*Read()),hi=(uint)(Read()+256*Read());
                uint left=live&~(lo|hi);
                Require((lo&hi)==0 && ((lo|hi)&~live)==0 && live!=left);
                for(uint t=lo;t!=0;t&=t-1)Require(P[TrailingZeroCount(t)].down==0);
                for(uint t=hi;t!=0;t&=t-1)Require(P[TrailingZeroCount(t)].up==0);
                q-=PopCount(lo);Require(q>=1 && q<=PopCount(left));
                for(uint t=left;t!=0;t&=t-1){
                    int j=TrailingZeroCount(t);
                    Q[j].down=P[j].down&left;
                    Q[j].up=P[j].up&left;
                }
                uint rem=Reduce(Q,left,ref q);
                if(Proof(Q,rem,q,r)){pinned=true;pins++;}
                continue;
            }
            int x=a>>4,y=a&15;
            uint X=1u<<x,Y=1u<<y;
            Require(x!=y && ((X|Y)&~live)==0 && ((P[x].down|P[x].up)&Y)==0);
            uint before=P[x].down|X,after=P[y].up|Y;
            Unsafe.CopyBlockUnaligned(Q,P,128);
            for(uint t=before;t!=0;t&=t-1)Q[TrailingZeroCount(t)].up |= after;
            for(uint t=after;t!=0;t&=t-1)Q[TrailingZeroCount(t)].down |= before;
            uint child=Reduce(Q,live,ref q);
            if(Proof(Q,child,q,r-1)){
                // Failure after x<y also excludes the weaker assumption
                // i<j for i<=x and y<=j.
                for(uint t=before;t!=0;t&=t-1)covered[TrailingZeroCount(t)] |= after;
            }
        }
    }
    static bool Proof(Row* P,uint live,int k,int r){
        if(((++steps)&65535)==0 && watch.Elapsed.TotalSeconds>90)throw new TimeoutException();
        int op=Read();
        if(op==0)return false; // no assertion
        int n=PopCount(live);
        Require(n>=2 && r>=0 && k>=1 && k<=n);
        if(op==1){
            Require(n>(1<<r) || ((k==1||k==n) && r<n-1));
            return true;
        }
        if(op==2){Memorize(live,k,r,P,true);cited++;return true;}
        if(op==3||op==4){
            Require(Bound(P,live,k,r,op==4));inequalities++;
        }else{
            Require(op==5 && r>0);
            if(!Split(P,live,k,r))return false;
            exhausted++;
        }
        Memorize(live,k,r,P,false);
        return true;
    }
    static void Main(string[] args){
        try{
            int n=int.Parse(args[0]),k=int.Parse(args[1]),r=int.Parse(args[2]),bits=int.Parse(args[3]);
            Require(n>=2 && n<=15 && k>=1 && k<=n && r>=0 && r<=29 && bits>=8 && bits<=25);
            using var source=File.OpenRead(args[4]);
            using var zip=new GZipStream(source,CompressionMode.Decompress);
            file=zip;
            Require(Read()==83 && Read()==49 && Read()==n && Read()==k && Read()==r);
            proofs=new Memo[1<<bits];hashMask=proofs.Length-1;
            Row* P=stackalloc Row[16];new Span<Row>(P,16).Clear();
            Require(Proof(P,(1u<<n)-1,k,r));
            Require(start==end && file.ReadByte()==-1);
            Console.WriteLine("VERIFIED n={0} k={1} excluded={2} file={3}",n,k,r,args[4]);
        }catch(Exception e){
            Console.WriteLine("REJECTED {0} {1}",e.GetType().Name,e.Message);Environment.ExitCode=1;
        }
        Console.WriteLine("seconds={0:F3} nodes={1} unique={2} citations={3} mass={4} pins={5} provedInternal={6} peakMB={7}",watch.Elapsed.TotalSeconds,steps,stored,cited,inequalities,pins,exhausted,Process.GetCurrentProcess().PeakWorkingSet64/1000000);
    }
}
