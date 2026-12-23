"""Check independent.in from only the G12 generators and elementary enumeration.
No earlier model, modular data, normalizer file or generated table is read.
"""
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import hashlib
from pathlib import Path
if not __debug__: raise RuntimeError('Do not disable assertions')
# Appendix B transcription in split23/astra-benchmark/inputs/v5.json. Row vectors, high bit first.
matrices=[
    [67,13,124,102,1,7,4],
    [64,99,85,72,4,2,1],
    [67,47,92,99,68,66,2]]
gen=[tuple(reduce(xor,(v for j,v in enumerate(a) if i & (64>>j)),0) for i in range(128)) for a in matrices]
G={tuple(range(128))}
while True:
    more={tuple(m[i] for i in g) for m in gen for g in G}
    if more<=G:break
    G.update(more)
assert len(G)==12 and all(len(set(g))==128 for g in G)
def orbit(t):
    return {tuple(sorted(m[x] for x in t)) for m in G}
def lines(t):
    return {(x,y,x^y) for x,y in combinations(t,2) if y<x^y}
L=lines(range(1,128)); R={}
for r in sorted(L):
    o=orbit(r)
    if len(o)==12 and min(o)==r:
        i=len(R)//12
        for a in o:R[a]=i
assert len(R)==214*12 and len(L)==2667
blocks={tuple(sorted((a,b,a^b,c,a^c,b^c,a^b^c))) for a,b,y in L for c in range(1,128) if c not in (a,b,y)}
assert len(blocks)==11811
short=[];full={};tot=0
for t in sorted(blocks):
    o=orbit(t)
    if min(o)!=t:continue
    footprint=frozenset.union(*(frozenset(lines(p)) for p in o))
    if len(footprint)!=7*len(o):continue
    s=frozenset(R[l] for l in footprint if l in R)
    if len(o)==12:
        assert len(s)==7
        full[tot]=s
    else:short.append((len(o),footprint,s))
    tot+=1
assert len(full)==718 and len(short)==29
with open('independent.in') as f:
    def get():return list(map(int,f.readline().split()))
    tags=[];masks=[]
    for j in full:
        k,h,*row=get()
        assert k==j and len(row)==7 and set(row)==full[j]
        tags.append(h);masks.append(sum(1<<r for r in row))
    cat=get()
    perms=[tuple(get()) for _ in range(8)]
    n,*roots=get()
    assert len(roots)==n==54
    for _ in range(4):
        k,*a=get();assert k==len(a)
        assert all(not(masks[i]&masks[j]) for i,j in combinations(a,2))
    assert not f.read().strip()
assert len(cat)==214 and [cat.count(j) for j in range(9)]==[5,16,16,32,32,16,5,32,32]
assert [sum(q[0]<=x<=q[1] for x in cat) for q in [(9,12),(13,18),(19,23)]]==[4,12,12]
assert min(cat)==0 and max(cat)==23
common=['0123377','1124488','2225556','3334446','3457788']
for h,s in zip(tags,full.values()):
    a=sorted(cat[r] for r in s)
    if 0<=h<5: assert a==list(map(int,common[h]))
    else:
        assert a[0]==a[3] and a[0] in (3,4,5,7,8)
        l,r={5:(9,12),6:(13,18),7:(19,23)}[h]
        assert l<=a[4] and a[6]<=r
assert Counter(tags)==dict(enumerate((120,120,32,72,248,8,54,64)))
# Graph automorphisms alone suffice here. Recover the action on the 37 special rows
# by their sets of incident full columns. Do not rely on an external symmetry claim.
core=[r for r,x in enumerate(cat) if x<=2]
signature={frozenset(j for j,m in enumerate(masks) if (m>>r)&1):i for i,r in enumerate(core)}
assert len(signature)==37
inc=[{i for i,m in enumerate(masks) if v&m} for v in masks]
row_actions=[]
assert len(set(perms))==8
for p in perms:
    assert sorted(p)==list(range(718)) and [tags[j] for j in p]==tags
    assert all({p[j] for j in inc[i]}==inc[p[i]] for i in range(718))
    assert all(tuple(p[i] for i in q) in perms for q in perms)
    row_actions.append([signature[frozenset(p[j] for j in s)] for s in signature])
assert all(sorted(b)==list(range(37)) for b in row_actions)
# A single root covered by an image of each short family is enough.
def image(m,b):return sum(1<<r for i,r in enumerate(b) if m&(1<<i))
expanded={image(m,b) for m in roots for b in row_actions}
assert len(expanded)==264 and min(m.bit_count() for m in expanded)>=5 and max(expanded)<2**37
def families(start,w,used,proj):
    yield w,proj
    for i in range(start,len(short)):
        score,fp,v=short[i]
        if used.isdisjoint(fp):
            yield from families(i+1,w+score,used|fp,proj|v)
counts=Counter()
for w,s in families(0,0,set(),set()):
    counts[0]+=1
    if w<22:continue
    z=sum(1<<i for i,r in enumerate(core) if r in s)
    assert any(z&v==v for v in expanded)
    counts[1]+=1
assert (counts[0],counts[1])==(41700,20176)
print('checked geometry, all 718 columns, patterns, capacity sizes and eight graph actions')
print('all',counts[1],'qualifying short families map to one of',n,'roots')
print('independent.in',hashlib.sha256(Path('independent.in').read_bytes()).hexdigest())
