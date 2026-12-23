"""Rebuild the bare incidence instance from generators and test labels and jobs."""
import sys
import json
from itertools import product, combinations
from functools import reduce
from operator import xor
from pathlib import Path
from collections import Counter
if not __debug__: raise ValueError('enable assertions')
base = Path(sys.argv[1]) if len(sys.argv)>1 else Path('data')
def read(name, skip=0):
    return [tuple(map(int, x.split())) for x in (base/name).read_text().splitlines()[skip:]]
def action(M):
    rows=[int(x,2) for x in M]
    return bytes(reduce(xor,(v for j,v in enumerate(rows) if i & (64>>j)),0) for i in range(128))
def group(gs):
    out=[bytes(range(128))]
    for a in out:
        for b in gs:
            perm=bytes(b[i] for i in a)
            if perm not in out: out.append(perm)
            assert len(out)<=12
    assert len(out)==12 and all(sorted(p)==list(range(128)) for p in out)
    return out
G=group([action(s.split()) for s in json.loads((base/'inputs/v5.json').read_text())['12']])
assert set(G)==set(group([action(M) for M in json.loads((base/'inputs/groups.json').read_text())['G12,1']['gens']]))
def orbit(points):
    return {tuple(sorted(g[x] for x in points)) for g in G}
# Build each binary space by adjoining its least new element to the span.
def spaces(span,k):
    if not k:
        yield span
        return
    for i in range(1+max(span),128):
        coset=[i^j for j in span]
        if min(coset)==i:
            yield from spaces(span+sorted(coset),k-1)
def orbits(k):
    seen=set()
    for points in spaces([0],k):
        key=tuple(points[1:])
        if key in seen: continue
        O=orbit(key)
        assert not O&seen
        seen.update(O)
        yield O
    assert len(seen)=={2:2667,3:11811}[k]
lines=sorted(orbits(2),key=min)
index={a:i for i,O in enumerate(lines) for a in O}
long=[i for i,O in enumerate(lines) if len(O)==12]
full=[]; short=[]
for O in orbits(3):
    rep=min(O)
    ids=[index[a] for a in combinations(rep,3) if a[0]^a[1]==a[2]]
    assert len(ids)==7
    freq=Counter(ids)
    if any(n*len(O)>len(lines[i]) for i,n in freq.items()): continue
    assert all(n*len(O)==len(lines[i]) for i,n in freq.items())
    if len(O)==12: full.append(tuple(sorted(long.index(i) for i in ids)))
    else: short.append((len(O),sum(1<<i for i in freq)))
assert (len(long),len(full),len(short))==(214,718,29)
cols=[v[1:] for v in read('union27.rows',1)]
assert sorted(cols)==sorted(full)
def scores(i,used,n):
    yield n
    for j in range(i,len(short)):
        w,mask=short[j]
        if not used & mask: yield from scores(j+1,used|mask,n+w)
s=list(scores(0,0,0))
assert (len(s),max(s))==(41700,33)
print('G',len(G),'lines',len(lines),'full columns',len(full),'short choices',len(s),'max short',max(s))
rows=read('u27.data',1)
lifts=read('lift4.txt')
assert len(rows)==len(lifts)==214
assert all(len(u)==26 and 0<=u[0]<24 and 0<=u[1]<2**54 and all(0<=x<3 for x in u[2:18]) for u in rows)
assert all(len(u)==2 and all(0<=j<2**22 for j in u) for u in lifts)
data=read('core.txt')
classes=[[i for i,row in enumerate(rows) if row[0]==c] for c in range(24)]
assert all(u[0]==len(C)>0 for u,C in zip(data,classes))
assert all(rows[i]+lifts[i]==data[24+i] and rows[i][-8:]==data[rows[i][0]][1:9] for i in range(214))
assert data[239]==(2,0)
for C in full:
    assert not reduce(xor,(rows[i][1] for i in C))
    assert all(not sum(rows[i][j] for i in C)%(3 if j<18 else 101) for j in range(2,26))
    assert all(not sum(data[rows[i][0]][j] for i in C)%3 for j in range(9,17))
    assert all(not sum((lifts[i][0]>>j&1)+2*(lifts[i][1]>>j&1) for i in C)%4 for j in range(22))
print('zero sums checked on every column for all supplied label components')
# Use actual column symmetries only in the comparison with the saved support set.
acts=set(data[-8:])
assert len(acts)==8 and all(sorted(a)==list(range(214)) and sorted(tuple(sorted(a[i] for i in c)) for c in full)==sorted(full) for a in acts)
assert all(tuple(a[i] for i in b) in acts for a in acts for b in acts)
print('checked 8 column-family permutations and closure')
p=read('p2.jobs')
assert p[:2]==[(84713,1),(1,0)] and len(p)==84715
d=data[:24]
mod=[101]*8+[3]*8
t=[sum(r[0]*r[j+1] for r in d)%m for j,m in enumerate(mod)]
jobs=[v[1:] for v in p[2:]]
assert all(len(v)==25 and v[0]==0 and sum(v)==25 for v in p[2:])
assert jobs==sorted(set(jobs))
# Independently count solutions by eliminating columns that only occur in one block.
def part(ii,eq):
    for ns in product(*(range(1+d[i][0]) for i in ii)):
        if all((sum(k*d[i][1+j] for i,k in zip(ii,ns))-t[j])%mod[j]==0 for j in eq):
            yield ns
groups=[(range(9,13),(3,4)),(range(13,19),(2,)),(range(19,24),(0,1))]
for ii,eq in groups:
    assert all(not d[i][1+j] for i in range(24) if i not in ii for j in eq)
assert all(not d[i][1+j] for i in range(9) for j in (9,10,11))
tails=[a+b+c for a,b,c in product(*(list(part(ii,eq)) for ii,eq in groups))
       if sum(a+b+c)<=25 and all((sum(k*r[j+1] for r,k in zip(d[9:],a+b+c))-t[j])%3==0 for j in (9,10,11))]
print('suffix choices after local equations',len(tails),Counter(map(sum,tails)),flush=True)
for v in jobs:
    assert all(0<=k<=r[0] for k,r in zip(v,d))
    assert all(sum(k*r[j+1] for k,r in zip(v,d))%m==t[j] for j,m in enumerate(mod))
print('validated',len(jobs),'distinct sorted profiles')
# Split the first nine classes 5+4. Count via the eight remaining congruences.
coords=[5,6,7,8,12,13,14,15]
def choices(i,end,n=0,v=(0,)*8):
    if i==end:
        yield (n,*v)
        return
    for k in range(min(25-n,d[i][0])+1):
        yield from choices(i+1,end,n+k,tuple((a+k*d[i][1+j])%mod[j] for a,j in zip(v,coords)))
left=Counter(choices(0,5))
right=sorted(choices(5,9))
count=0
for tail in tails:
    limit=25-sum(tail)
    a,b,c,e,f,g,h,q=[t[j]-sum(r[j+1]*k for r,k in zip(d[9:],tail)) for j in coords]
    for n,A,B,C,E,F,H,I,J in right:
        if n>limit: break
        count+=left.get((limit-n,(a-A)%101,(b-B)%101,(c-C)%101,(e-E)%3,(f-F)%3,(g-H)%3,(h-I)%3,(q-J)%3),0)
assert count==len(jobs)
print('complete profile count by 5+4+15',count)
packing=set(read('walk1.txt'))
assert len(packing)==321
used=set(); family=Counter()
while packing:
    p=min(packing)
    O=orbit(p)
    assert O<=packing
    packing-=O
    family[len(O)]+=1
    for plane in O:
        assert len(plane)==len(set(plane))==7 and 0<min(plane)<=max(plane)<128
        for a,b in combinations(plane,2):
            assert (a^b) in plane and (a,b) not in used
            used.add((a,b))
assert len(used)==321*21 and family[12]==25
print('verified 321-plane control, orbit sizes and counts',sorted(family.items()))
