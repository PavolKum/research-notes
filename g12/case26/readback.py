"""Short check of the checkpoint files in the portable verification bundle."""
import json
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
rows=json.loads(Path('second.json').read_bytes())
assert len({r['file'] for r in rows})==len(rows)>0
assert all(r['k'] in ('high','low') for r in rows)
checked=0
for mode in ('low','high'):
    size=range(10) if mode=='low' else (9,10)
    for k in size:
        group=sorted((r for r in rows if r['k']==mode and r.get('x',r.get('f'))==k),key=lambda r:r['start'])
        assert group
        n=group[0]['canonical'] if mode=='low' else 54
        end=0;total=visits=hits=0
        for r in group:
            assert r['start']==end and r['stop']>end
            checked+=1
            path=Path(r['file'])
            assert path.name==str(path) and str(path).startswith('check_')
            lines=path.read_text().splitlines()
            last=lines[-1].split()
            assert last[:5]==['finished',mode,str(k),str(end),str(r['stop'])]
            data=last[5:last.index('sec')]
            fields={a:int(b) for a,b in zip(data[::2],data[1::2])}
            assert fields['full']==0
            assert all(fields[t]==r[t] for t in fields if t not in ('visits','nodes'))
            if mode=='high':
                assert len(lines)==r['stop']-end+1 and fields['sets']==0
                assert [int(l.split()[0]) for l in lines[:-1]]==list(range(end,r['stop']))
                assert sum(int(l.split()[2]) for l in lines[:-1])==fields['roots']
                total+=fields['roots']
            else:
                assert fields['canonical']==n
                total+=fields['sets']
            end=r['stop'];visits+=fields['nodes'];hits+=fields['full']
        assert end==n
        expected=[0,0,0,0,0,8870,128640,330835,219607,49072] if mode=='low' else {9:63145160,10:476854}
        assert total==expected[k] and hits==0
        print(mode,k,'end',n,'leaves',total,'nodes',visits,'hits',hits)
assert len(rows)==checked
print('all',checked,'ranges covered')
