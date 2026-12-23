"""Compare every raw replay result against the symmetry expansion."""
from pathlib import Path
from collections import Counter
import hashlib
import struct
import sys
if not __debug__: raise ValueError('enable assertions')
base = Path(sys.argv[1]) if len(sys.argv)>1 else Path('data')
def read(file):
    return [tuple(map(int,line.split())) for line in (base/file).read_text().splitlines()]
actions=read('core.txt')[-8:]
text=read('complete.sets')
binary=(base/'complete.bin').read_bytes()
assert text[0]==(41879,) and len(text)==41880 and len(binary)==32*41879
def mask(rows):
    x=0
    for i in rows:
        assert 0<=i<214
        x|=1<<i
    assert x.bit_count()==25
    return x
def words(x):
    return struct.unpack('<4Q',x.to_bytes(32,'little'))
expected=set()
reps=set()
orbit_sizes=Counter()
for n,*rows in text[1:]:
    assert n==len(rows)==25
    canonical=mask(rows)
    orbit={mask(a[i] for i in rows) for a in actions}
    assert canonical==min(orbit,key=words) and expected.isdisjoint(orbit)
    expected.update(orbit)
    reps.add(canonical)
    orbit_sizes[len(orbit)]+=1
assert set(struct.iter_unpack('<4Q',binary))==set(map(words,reps))
print('verified saved representatives',len(reps),'orbits by size',sorted(orbit_sizes.items()),'expansion',len(expected),flush=True)
units=[('bare00',0,36136,0,1),('bare01',36136,62214,0,1),('bare02',62214,70696,0,1),('bare03',70697,84713,0,1)]
units.extend((f'raw{i:02}',70696,70697,i,75) for i in range(75))
jobs=[j[1:] for j in read('p2.jobs')[2:]]
lookup={v:j for j,v in enumerate(jobs)}
core=read('core.txt')[24:238]
classes=[r[0] for r in core]
C=sorted((i for i in range(214) if classes[i]==7),key=lambda i:(core[i][1],i))
from math import comb
got=set()
byprofile=Counter()
totals=Counter()
visits=0;peak=0;elapsed=0
for name,a,b,i,n in units:
    last=Path(name+'.log').read_text().splitlines()[-1].split()
    assert last[:5]==['DONE',str(a),str(b),str(i),str(n)]
    info=dict(zip(last[5::2],last[6::2],strict=True))
    assert int(info['active'])==int(info['searched'])
    visits+=int(info['visits']);peak=max(peak,int(info['peak_table_bytes']));elapsed+=float(info['seconds'])
    count=0
    with open(name+'.set') as f:
        for line in f:
            w=tuple(map(int,line.split()))
            x=int.from_bytes(struct.pack('<4Q',*w),'little')
            assert x.bit_count()==25 and x in expected and x not in got
            v=[0]*24
            lo=x
            while lo:
                bit=lo&-lo
                v[classes[bit.bit_length()-1]]+=1
                lo-=bit
            idx=lookup[tuple(v)]
            assert a<=idx<b
            if idx==70696:
                positions=[j for j,t in enumerate(C) if x>>t&1]
                rank=sum(comb(p,k+1) for k,p in enumerate(positions))
                assert len(positions)==4 and 35960*i//n<=rank<35960*(i+1)//n
            byprofile[idx]+=1
            got.add(x);count+=1
    assert int(info['sets'])==count
    totals[a]+=count
assert got==expected and len(got)==330034
print('raw sets by first profile',sorted(totals.items()))
print('hit profiles',len(byprofile),'unique raw sets',len(got),'missing 0 extra 0 duplicates 0')
print('join visits',visits,'peak table bytes',peak,'solver seconds',round(elapsed,3))
digest=hashlib.sha256()
for x in sorted(got):digest.update(x.to_bytes(32,'little'))
print('SHA256 increasing unsigned masks as 32-byte little-endian',digest.hexdigest())
