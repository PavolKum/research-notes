"""Verify that the row and transposed actions are conjugate."""
from functools import reduce
from operator import xor
from pathlib import Path
import json

def mul(x,A):
    return reduce(xor,(row for i,row in enumerate(A) if x & (64>>i)),0)

def group(gs):
    G=[tuple(64>>i for i in range(7))]
    for M in G:
        for g in gs:
            p=tuple(mul(row,g) for row in M)
            if p not in G:G.append(p)
            if len(G)>12:raise ValueError("unexpected group size")
    if len(G)!=12:raise ValueError("order is not 12")
    return G

def verify(J):
    if sorted(mul(i,J) for i in range(128))!=list(range(128)):
        raise ValueError("singular map")
    G=json.loads(Path(__file__).with_name('case27').joinpath('data/inputs/v5.json').read_text())['12']
    G=[tuple(int(row,2) for row in s.split()) for s in G]
    T=[tuple(sum(64>>i for i in range(7) if g[i]&(64>>j)) for j in range(7)) for g in G]
    left={tuple(mul(row,J) for row in m) for m in group(G)}
    right={tuple(mul(row,m) for row in J) for m in group(T)}
    if left!=right:raise ValueError("not a conjugacy")

verify((8,33,10,86,15,31,39))
try:verify((64,32,16,8,4,2,1))
except ValueError:pass
else:raise RuntimeError('identity negative control failed')
print('PASS: G J = J G-transposed and J is invertible. Identity rejected.')
