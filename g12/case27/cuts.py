"""Small separating linear forms. Python >= 3.10, run with assertions."""
from collections import Counter
from itertools import product, combinations
from math import comb, prod
from pathlib import Path
import sys
if not __debug__: raise ValueError('enable assertions')
base = Path(sys.argv[1]) if len(sys.argv)>1 else Path('data')
def read(name, skip=0):
    return [list(map(int, x.split())) for x in (base/name).read_text().splitlines()[skip:]]
jobs=read('p2.jobs',2)
rows=read('u27.data',1)
cols=[v[1:] for v in read('union27.rows',1)]
assert len(jobs)==84713 and len(rows)==214 and len(cols)==718
classes=[[i for i,row in enumerate(rows) if row[0]==c] for c in range(24)]
old=[0,0,1,3,5,1,1,4,6,0,0,0,1]+[0]*11
bad=(18,23,210)
print("old numbers",prod(comb(len(C),n) for C,n in zip(classes,old)),4200000000*250000000000)
for i in bad: old[rows[i][0]]+=1
assert jobs[36135]==[0]+old
print("old 22 plus",bad,"->",36135,old)
def dual(A,p):
    # All linear forms constant within each active tail class
    v=[]
    for C in classes[3:]:
        if not 0<profile[rows[C[0]][0]]<len(C): continue
        v.extend([[(a-b)%p for a,b in zip(A[i],A[C[-1]])] for i in C[:-1]])
    pivots=[]
    for j in range(len(A[0])):
        k=len(pivots)
        i=next((i for i in range(k,len(v)) if v[i][j]),None)
        if i is None: continue
        v[i],v[k]=v[k],v[i]
        v[k]=[(z*pow(v[k][j],-1,p))%p for z in v[k]]
        for i in range(len(v)):
            if i!=k and v[i][j]: v[i]=[(a-v[i][j]*b)%p for a,b in zip(v[i],v[k])]
        pivots.append(j)
    for j in range(len(A[0])):
        if j in pivots: continue
        form=[0]*len(A[0]); form[j]=1
        for k,r in enumerate(pivots): form[r]=-v[k][j]%p
        yield [sum(a*b for a,b in zip(form,u))%p for u in A]
for idx in (36135,62213):
    profile=jobs[idx][1:]
    choices=[a+b+c for a,b,c in product(*(combinations(C,n) for C,n in zip(classes[:3],profile)))]
    print(idx,len(choices), 'prefix choices')
    codes=[]
    for p,A in [(2,[[(x[1]>>j)&1 for j in range(54)] for x in rows]), (3,[x[2:18] for x in rows])]:
        for z in dual(A,p):
            assert all(sum(z[i] for i in c)%p==0 for c in cols)
            need=sum(z)
            for C,n in zip(classes[3:],profile[3:]):
                if 0<n<len(C): assert len(set(z[i] for i in C))==1
                need-=sum(z[i] for i in C[:n])
            codes.append((p,z,need%p,{j for j,c in enumerate(choices) if sum(z[i] for i in c)%p!=need%p}))
    remain=set(range(len(choices)))
    while remain:
        p,z,t,reject=max(codes,key=lambda u:len(remain & u[-1]))
        assert remain & reject
        remain-=reject
        print("mod",p,"prefix needs",t,"remaining",len(remain),"row weights 0..213",''.join(map(str,z)))
    print("verified",idx)
A=set(range(28)); B=set(range(209,214))
C=set(range(8))|set(range(10,14))|set(range(18,22))
D=set(range(4,16))|set(range(22,26))
assert not A&B and C|D<=A
assert A|B<=set(sum(classes[:3],[]))
assert A-(C|D)=={16,17,26,27}<=set(classes[0])
assert not B.intersection(classes[2]) and set(classes[0]+classes[1])<=A|B
for S,p,t in [(A,3,1),(B,2,1),(C,2,0),(D,2,0)]:
    assert len(S)%p==t and all(len(S.intersection(c))%p==0 for c in cols)
covered=[i for i,j in enumerate(jobs) if sum(j[1:4])==4 and j[3]==1]
assert {36135,62213}<=set(covered)
print("four-mask certificate covers",len(covered),"profiles including both direct cuts")
