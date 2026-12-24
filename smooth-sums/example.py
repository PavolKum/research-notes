"""Find and independently check a close sum. No Lean installation needed."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

START = 21_321_295
LAST = 51_814_505
BASE = 1_913_758
EARLY = (
    (4100625,4428675,4782969),
    (7971615,9765625),
    (17578125,18984375),
    (31640625,34171875,36905625),
    (61509375,66430125,71744535),
)

def smooth(bound, primes=(2,3,5)):
    values=[1]
    for p in primes:
        values=[x*p**j for x in values for j in range(bound.bit_length()) if x*p**j<=bound]
    return sorted(values)

ODDS = smooth(480000000,(3,5))
TERMS = tuple(v for v in smooth(4*BASE//3) if v>=BASE)

def triple(b):
    d=1
    while b>360000000*d:
        d*=3
    return tuple(a*d for a in ODDS if b<=a*d and 3*a*d<=4*b)[:3]

def works(n,xs):
    if not xs or len(set(xs))!=len(xs) or min(xs)<1 or sum(xs)!=n:return False
    if 3*max(xs)>4*min(xs):return False
    for v in xs:
        for p in 2,3,5:
            while v%p==0:v//=p
        if v!=1:return False
    return True

def reconstruct(n,terms,tables):
    out=[]
    for i in reversed(range(len(terms))):
        if not (tables[i]>>n)&1:
            out.append(terms[i])
            n-=terms[i]
    if n:raise ValueError('invalid subset table')
    return out

@lru_cache(maxsize=1)
def initial():
    a=[1]
    for v in TERMS:a.append(a[-1]|(a[-1]<<v))
    return a

def direct(n):
    ns=smooth(n)
    if ns[-1]==n:return [n]
    allowed=set(ns)
    for a in reversed(ns):
        if a<n-a and 3*(n-a)<=4*a and n-a in allowed:return [a,n-a]
    candidates=[]
    for i,a in enumerate(ns):
        w=[v for v in ns[i:] if 3*v<=4*a]
        total=sum(w)
        if total>=n:candidates.append((abs(total-2*n),w))
    for _,terms in sorted(candidates):
        table=1
        for v in terms:table|=table<<v
        if (table>>n)&1:
            a=[1]
            for v in terms:a.append(a[-1]|(a[-1]<<v))
            return reconstruct(n,terms,a)
    return []

def represent(n):
    if n<1:raise ValueError('positive integers only')
    if n<START:
        out=direct(n)
    else:
        b,x,y=BASE,START,LAST
        levels=[]
        while n>y:
            b*=2
            i=len(levels)
            odds=EARLY[i] if i<len(EARLY) else triple(b)
            levels.append((x,y,odds))
            x,y=2*x+odds[0],2*y+sum(odds[1:])
            if not (x<=levels[-1][1] and 2*x+3*b<=y):
                raise ValueError('coverage gap')
        out=[]
        m,f=n,1
        for x,y,odds in reversed(levels):
            options=(s for k in range(m%2,len(odds)+1,2) for s in combinations(odds,k))
            take=next(s for s in options if 2*x<=m-sum(s)<=2*y)
            m=(m-sum(take))//2
            out.extend(f*v for v in take)
            f*=2
        out.extend(f*v for v in reconstruct(m,TERMS,initial()))
    if not out:
        if n not in set(map(int,Path(__file__).with_name('exceptions.txt').read_text().split())):
            raise ValueError('unexpected gap')
    elif not works(n,out):raise ValueError('invalid construction')
    return sorted(out)

def test():
    nums=[1,2,3,7,137,427,773,774,85211,85212,1000003,START-1,START,LAST,LAST+1,
          10**12+1,10**40+123,10**100+7]
    for n in nums:
        w=represent(n)
        if bool(w)!=(n not in {137,427,773,85211}):
            raise ValueError((n,w))
    for n,w in [(0,[]),(2,[1,1]),(7,[7]),(5,[2,3]),(8,[4,5])]:
        if works(n,w):raise ValueError('negative control')
    print('PASS:',len(nums),'targets, 5 false witnesses rejected')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:test()
    else:
        for arg in sys.argv[1:] or ['85211','85212','51814506']:
            n=int(arg)
            xs=represent(n)
            print(n,'=', ' + '.join(map(str,xs)) if xs else 'no representation within 4/3')
