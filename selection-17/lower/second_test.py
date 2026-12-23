"""Reproduce the different-language check and require explicit rejection."""
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()
if not exe.is_file():
    raise SystemExit('Pass the compiled checker path as the first argument')
subprocess.run([sys.executable,'-I','-B','mutations.py'],cwd=root,check=True)

def test(n,k,r,b,name,expected=None):
    p=subprocess.run([str(exe),str(n),str(k),str(r),str(b),name],
                     cwd=root,text=True,capture_output=True,timeout=300)
    if expected is not None:
        if p.returncode or not p.stdout.startswith(f'PASS {n} {k} {r} nodes={expected} '):
            raise RuntimeError(f'{name} failed: {p.stderr} {p.stdout}')
        print(p.stdout.strip())
    else:
        if p.returncode!=1 or 'REJECTED at node' not in p.stderr:
            raise RuntimeError('Expected rejection for '+name)
        if 'retagged' in name and not int(p.stderr.split('node ')[1].split(':')[0])>1:
            raise RuntimeError('Expected an internal rejection for '+name)
        print(name,p.stderr.strip())

test(6,3,7,12,'six-small.gz',11)
for error in ['missing-move','no-claim','uncited','weak-count','truncated','self',
              'invalid-low','invalid-high','skipped','trailing','larger-budget']:
    test(6,3,7+(error=='larger-budget'),12,'tests/six-'+error+'.bad')
test(6,3,8,12,'positive.gz')
test(15,8,25,12,'six.gz')
for n,k,r,b,name,nodes in [(15,4,22,22,'four',754288),(14,5,22,22,'five',1630300),
                           (15,6,25,25,'six',99911534)]:
    test(n,k,r+1,14,'tests/'+name+'-retagged.bad')
    test(n,k,r,b,name+'.gz',nodes)
print('PASS: three exclusions, small control, 16 negative controls')
