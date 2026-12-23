"""Run a batch of bare jobs in a fresh directory, 0 ordinary or 1..15 special."""
from pathlib import Path
from subprocess import run
from sys import argv
from time import monotonic
def units(batch):
    assert 0<=batch<=15
    if batch==0:
        yield 'bare00',0,36136,0,1
        yield 'bare01',36136,62214,0,1
        yield 'bare02',62214,70696,0,1
        yield 'bare03',70697,84713,0,1
    else:
        for i in range(5*(batch-1),5*batch):
            yield f'raw{i:02}',70696,70697,i,75
if __name__=='__main__':
    if not __debug__: raise ValueError('enable assertions')
    exe,inputs,batch=argv[1:]
    start=monotonic()
    for name,a,b,i,n in units(int(batch)):
        with open(name+'.log','xb') as log:
            run([str(Path(exe).resolve()), inputs,str(a),str(b),name+'.set',str(i),str(n)],
                check=True,stdout=log,timeout=98-(monotonic()-start))
        last=Path(name+'.log').read_text().splitlines()[-1]
        assert last.startswith(f'DONE {a} {b} {i} {n} ')
        print(last,flush=True)
