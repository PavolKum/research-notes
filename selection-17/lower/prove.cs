// Exact bounded selection for up to 15 keys. Labels stay fixed in U/D.
// Only full encodings can hit the cache. Bucket collisions evict entries.
using System;
using System.IO;
using System.Numerics;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Runtime.Intrinsics.X86;
using static System.Numerics.BitOperations;

unsafe static partial class Exact {
    const int N=16;
    static long[] stats=new long[32];
    static long skipped, calls, probes, hits, prunes, work, evictions, expanded, quick;
    static Stopwatch sw = new Stopwatch();
    static double limit;
    static int flags;
    // Encode the strictly lower triangle in topological order (<=105 bits).
    // bits 105..112 represent n,k. Cache fields sit above the encoding.
    const int SHIFT=49;
    const ulong LOWER=(1UL<<SHIFT)-1;
    struct Key{
        public ulong a,b;
        public bool Eq(Key x) => (a==x.a)&((b&LOWER)==x.b);
        public int No => (int)(b>>SHIFT)&31;
        public int Yes => (int)(b>>(SHIFT+5))&31;
        public ulong Hash(){
            ulong h=a*0x9E3779B185EBCA87ul + (b&LOWER)*0xC2B2AE3D27D4EB4Ful;
            h=(h^(h>>31))*0x9FB21C651E98DF25ul;
            return h^(h>>28);
        }
    }
    static Key[] store;
    static byte[] buffer=new byte[1<<18];
    static int next;
    static Stream output;
    static long length;
    static void Write(int x){
        if(next==buffer.Length){output.Write(buffer,0,next);next=0;}
        buffer[next++]=(byte)x;length++;
    }
    static bool Tiny(bool possible){Write(possible?0:1);return possible;}
    static int mask;
    static int P(uint x) => PopCount(x);
    static int T(uint x) => TrailingZeroCount(x);
    static uint bit(int v) => 1u<<v;
    static uint low(uint x) => x & (0u-x);
    static bool Find(Key key,int h,int r,out bool ok){
        probes++;
        for(int i=h;i<h+4;++i){
            ref Key s=ref store[i];
            if(s.Eq(key)){
                if (r<s.No || r>=s.Yes) {
                    ok = r>=s.Yes;
                    hits++; return true;
                }
                break;
            }
        }
        ok=false;return false;
    }
    static bool Put(Key key,int h,int r,bool ok){
        int no=ok?0:r+1,yes=ok?r:31,j=h,rank=32;
        for(int i=h;i<h+4;++i){
            ref Key s=ref store[i];
            if(s.Eq(key)) {
                no=Math.Max(no,s.No);yes=Math.Min(yes,s.Yes);
                if(no>yes)throw new Exception("inconsistent table");
                j=i;rank=-1;break;
            }
            int v=s.b==0?0:s.Yes<31?s.Yes+1:s.No;
            if(v<rank){j=i;rank=v;}
        }
        if(rank>0){
            evictions++;
            if(rank>r+2)j=h+(int)((key.Hash()>>32)&3);
        }
        key.b|=((ulong)no<<SHIFT)|((ulong)yes<<(SHIFT+5));
        store[j]=key;

        return ok;
    }
    static Key Encode(uint A,int n,int k,uint* U,uint* D){
        uint* sig=stackalloc uint[N];
        uint* order=stackalloc uint[N];
        uint* pos=stackalloc uint[N];
        int j=0;
        for(uint a=A;a!=0;a&=a-1) {
            int v=T(a);
            sig[v]=(uint)(P(D[v])*16+P(U[v]));
        }
        for(uint a=A;a!=0;a&=a-1){
            int v=T(a); uint sum=0;
            for(uint x=U[v];x!=0;x&=x-1)sum+=sig[T(x)]*0x1d75u;
            for(uint x=D[v];x!=0;x&=x-1)sum+=sig[T(x)]*0xa843u;
            uint s=(sig[v]<<20)|((sum&65535u)<<4)|(uint)v;
            int b=j++;
            while(b>0 && order[b-1]>s){order[b]=order[b-1];--b;}
            order[b]=s;
        }
        Key key=default;
        int offset=0;
        for(int i=0;i<n;++i){
            uint s=0;int v=(int)order[i]&15;
            for(uint a=D[v];a!=0;a&=a-1)s|=pos[T(a)];
            if(offset<64){
                key.a|=(ulong)s<<offset;
                if(offset+i>64)key.b|=(ulong)s>>(64-offset);
            }else key.b|=(ulong)s<<(offset-64);
            pos[v]=bit(i);offset+=i;
        }
        key.b|=(ulong)(16*n+k)<<41;
        return key;
    }
    static long dropCount;
    static bool TryDrop(uint A,int n,int k,int r,uint* U){
        uint* D=U+N;
        uint hi=0,lo=0;
        for(uint a=A;a!=0;a&=a-1){
            int i=T(a);
            if(U[i]==0 && P(D[i])>=k-1)hi|=bit(i);
            if(D[i]==0 && P(U[i])>=n-k)lo|=bit(i);
        }
        if((flags&128)!=0 && n>=10 && r>=8 && (hi|lo)==0){
            int best=0;
            for(uint a=A;a!=0;a&=a-1){
                int i=T(a);
                if(U[i]!=0 && D[i]!=0)continue;
                bool upper=U[i]==0;
                uint* R=upper?D:U;
                uint f=R[i];int need=upper?2:3;
                if(P(f)<need)continue;
                uint covers=f;
                for(uint b=f;b!=0;b&=b-1)covers&=~R[T(b)];
                int score=2*(P(covers)-need+1)+(upper?1:0);
                if(P(covers)>=need && score>best){
                    best=score;hi=upper?bit(i):0;lo=upper?0:bit(i);
                }
            }
        }
        if((hi|lo)==0)return false;
        uint B=A&~(hi|lo);int l=k-P(lo);
        if(P(B)<3||l<=1||l>=P(B))return false;
        uint* W=stackalloc uint[2*N];
        for(uint t=B;t!=0;t&=t-1){
            int i=T(t); W[i]=U[i]&B;W[i+N]=D[i]&B;
        }
        // Removing several extremes can leave further elements out of range.
        Write(240);Write((int)lo);Write((int)(lo>>8));Write((int)hi);Write((int)(hi>>8));
        return !Recheck(B,l,r,W);
    }
    static bool Recheck(uint B,int k,int r,uint* W){
        int n=P(B);uint lo=0,hi=0;
        for(uint t=B;t!=0;t&=t-1){
            int i=T(t);
            if(P(W[i])>n-k)lo|=bit(i);
            if(P(W[i+N])>=k)hi|=bit(i);
        }
        B &= ~(lo|hi);
        for(uint t=B;t!=0;t&=t-1){
            int i=T(t);W[i]&=B;W[i+N]&=B;
        }
        return Win(B,P(B),k-P(lo),r,W);
    }
    // Sum 2^(number of minima outside L - 1) over all ideals L of size k-1.
    // Chosen must always be minimal among remaining keys. Earlier skipped
    // minimal keys are barred for this branch so no ideal is counted twice.
    static int Sum(uint A,int need,uint sources,uint choices,uint* U,uint* D,int cap){
        if(need==0)return 1<<(P(sources)-1);
        int score=0;
        while(choices!=0){
            uint z=low(choices);
            choices ^= z;
            uint B=A^z;
            uint added=0;
            for(uint f=U[T(z)];f!=0;f&=f-1){
                int v=T(f);
                if((D[v]&B)==0)added|=bit(v);
            }
            uint m=(sources^z)|added;
            score += need==1 ? 1<<(P(m)-1) : Sum(B,need-1,m,choices|added,U,D,cap-score);
            if(score>cap)break;
        }
        return score;
    }
    static int Mass(uint A,int k,uint* U,uint* D,int cap){
        uint m=0;
        for(uint t=A;t!=0;t&=t-1)if(D[T(t)]==0)m|=low(t);
        return Sum(A,k-1,m,m,U,D,cap);
    }
    [MethodImpl(MethodImplOptions.AggressiveInlining)]
    static void Copy(uint* src,uint* dst){
        Unsafe.CopyBlockUnaligned(dst,src,128);
    }
    // Add x<y and delete all vertices that are forced to lie strictly
    // on one side. The input state is reduced.
    static uint Add(uint A,ref int n,ref int k,uint* U,int x,int y){
        uint* D=U+N;
        uint a=D[x]|bit(x), b=U[y]|bit(y);
        uint lo=0,hi=0;
        for(uint f=a;f!=0;f&=f-1){
            int i=T(f); U[i]|=b;
            if(P(U[i])>n-k)lo|=bit(i);
        }
        for(uint f=b;f!=0;f&=f-1){
            int i=T(f); D[i]|=a;
            if(P(D[i])>=k)hi|=bit(i);
        }
        if((lo|hi)!=0){
            A &= ~(lo|hi);
            n=P(A);k-=P(lo);
            for(uint t=A;t!=0;t&=t-1){
                int i=T(t); U[i]&=A;D[i]&=A;
            }
        }
        return A;
    }
    static bool Child(uint A,int n,int k,int r,uint* U,int x,int y) {
        uint* W=stackalloc uint[2*N]; Copy(U,W);
        uint B=Add(A,ref n,ref k,W,x,y);
        return Win(B,n,k,r-1,W);
    }
    static bool Win(uint A,int n,int k,int r,uint* U) {
        if(((++calls)&32767)==0 && sw.Elapsed.TotalSeconds>limit)throw new TimeoutException();
        if(n<=1) return Tiny(true);
        if(k==1||k==n) return Tiny(n-1<=r);
        if(n>(1<<r)){quick++;return Tiny(false);}
        uint* D=U+N;
        Key key=Encode(A,n,k,U,D);
        int h=(int)key.Hash() & mask;
        if(Find(key,h,r,out bool ok)){Write(ok?0:2);return ok;}
        int cap=1<<r;
        if(r<23 && Mass(A,k,U,D,cap)>cap){
            ++prunes;Write(3);return Put(key,h,r,false);
        }
        if(r<23 && Mass(A,n+1-k,D,U,cap)>cap){
            ++prunes;Write(4);return Put(key,h,r,false);
        }
        Write(5);
        if(TryDrop(A,n,k,r,U)){++dropCount;Write(255);return Put(key,h,r,false);}
        expanded++;stats[r]++;
        // Identical strict upper/lower sets allow exact exchange of vertices.
        uint reps=0;uint* pairs=stackalloc uint[110];int l=0;
        for(uint a=A;a!=0;a&=a-1){
            int i=T(a);
            bool same=false;
            for(uint b=reps;b!=0;b&=b-1){
                int j=T(b);
                if(U[i]==U[j] && D[i]==D[j]){same=true;break;}
            }
            if(!same)reps|=bit(i);
            // If twins, compare against one twin as well (first 2 only).
            uint others = same?0:reps&~(D[i]|U[i]|bit(i));
            if(same){
                for(uint b=reps;b!=0;b&=b-1){
                    int j=T(b);
                    if(U[i]==U[j] && D[i]==D[j]){others=bit(j);break;}
                }
            }
            for(uint b=others;b!=0;b&=b-1){
                int j=T(b);
                int ij=(1+P(D[i]&~D[j]))*(1+P(U[j]&~U[i]));
                int ji=(1+P(D[j]&~D[i]))*(1+P(U[i]&~U[j]));
                int x=ij<=ji?i:j, y=i+j-x;
                int score=Math.Min(ij,ji)*64+Math.Max(ij,ji);
                uint z=(uint)(score*256+x*16+y);
                int t=l++;
                while(t>0 && pairs[t-1]<z){pairs[t]=pairs[t-1];--t;}
                pairs[t]=z;
            }
        }
        uint* blocked=stackalloc uint[N];
        new Span<uint>(blocked,N).Clear();
        for(int b=0;b<l;++b){
            uint pair=pairs[b];
            int x=(int)(pair>>4)&15, y=(int)pair&15;
            if((flags&16)!=0 && (((blocked[x]&bit(y))|(blocked[y]&bit(x)))!=0)){skipped++;continue;}
            work++; Write(x*16+y);
            if(Child(A,n,k,r,U,x,y)){
                if(U[x]==U[y] && D[x]==D[y]){Write(254);return Put(key,h,r,true);}
                Write(y*16+x);
                if(Child(A,n,k,r,U,y,x)){Write(254);return Put(key,h,r,true);}
                (x,y)=(y,x);
            }
            if((flags&16)!=0){
                uint bmask=U[y]|bit(y);
                for(uint a=D[x]|bit(x);a!=0;a&=a-1)blocked[T(a)] |= bmask;
            }
        }
        Write(255);return Put(key,h,r,false);
    }
    static void Main(string[] args){
        int n=int.Parse(args[0]),k=int.Parse(args[1]),r=int.Parse(args[2]);
        int bits=int.Parse(args[3]);
        if(n<1||n>15||k<1||k>n||r<0||r>29||bits<2||bits>25)throw new ArgumentException();
        limit=89;flags=211;
        store=new Key[1<<bits]; mask=(1<<bits)-4;
        uint* U=stackalloc uint[2*N]; new Span<uint>(U,2*N).Clear();
        Console.WriteLine("proof args {0}",String.Join(" ",args));
        using var dest=new FileStream(args[4],FileMode.CreateNew);
        using var zip=new System.IO.Compression.GZipStream(dest,System.IO.Compression.CompressionLevel.Fastest);
        output=zip;Write(83);Write(49);Write(n);Write(k);Write(r);
        sw.Start();
        try{
            bool got=Win(bit(n)-1,n,k,r,U);
            output.Write(buffer,0,next);
            Console.WriteLine(got?"FEASIBLE (no exclusion)":"EXCLUDED");
            Console.WriteLine("seconds={0:F3} calls={1} hits={2} prunes={3} expanded={4} drop={5} rawBytes={6} peakMB={7}",sw.Elapsed.TotalSeconds,calls,hits,prunes,expanded,dropCount,length,Process.GetCurrentProcess().PeakWorkingSet64/1000000);
        }catch(TimeoutException){
            Console.WriteLine("UNKNOWN (time limit), file is incomplete");
            Environment.ExitCode=2;
        }
    }
}
