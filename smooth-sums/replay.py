"""Rebuild from source and check both the theorem statements and exception data."""
from pathlib import Path
import tempfile,hashlib,shutil,re,sys,subprocess,os,time
if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(encoding='utf-8')
root=Path(__file__).resolve().parent
lean=sys.argv[1] if len(sys.argv)>1 else 'lean'
version=subprocess.check_output([lean,'--version'],text=True,encoding='utf8')
if not re.search(r'\b4\.24\.0\b',version):raise SystemExit('Lean 4.24.0 required')
print(version.strip(),flush=True)
shared=(root/'Shared.lean').read_text(encoding='utf8')
xs=list(map(int,re.search(r'def ex : List Nat := \[([0-9, ]+)\]',shared)[1].split(',')))
if xs!=sorted(set(xs)) or len(xs)!=1547 or xs[0]<1 or xs[-1]!=85211:raise ValueError('bad list')
if xs!=list(map(int,(root/'exceptions.txt').read_text().split())):raise ValueError('list mismatch')
print('List matches the Lean definition:',len(xs),'exceptions, maximum',xs[-1])
allowed={'propext','Quot.sound','Classical.choice'}
required={'E43.'+x for x in ('specification','large','lower','upper','count','classification','cutoff','result')}
reported=set()
start=time.monotonic()
with tempfile.TemporaryDirectory(prefix='four-thirds-') as name:
    cwd=Path(name)
    env=dict(os.environ,LEAN_PATH=name)
    modules=[p.stem for p in root.glob('*.lean')]
    checked=set()
    def build(mod):
        if mod in checked:return
        if mod not in modules or not mod.isidentifier():raise ValueError('unexpected import '+mod)
        path=root/(mod+'.lean')
        s=path.read_text(encoding='utf8')
        if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by|extern|elab|macro|run_tac|run_cmd)\b',s):
            raise ValueError('unexpected proof escape or syntax extension in '+mod)
        for group in re.findall(r'^import (.+)$',s,flags=re.M):
            for dep in group.split('--')[0].split():
                if dep!='Std':build(dep)
        shutil.copyfile(path,cwd/path.name)
        p=subprocess.run([lean,'-j','1','-M','840','-o',mod+'.olean',path.name],cwd=cwd,env=env,
                         text=True,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
        if p.returncode or 'warning:' in p.stdout or 'error:' in p.stdout:
            raise RuntimeError(mod+' failed: '+p.stdout[:2000])
        for th,ax in re.findall(r"'([^']+)' depends on axioms: \[(.*?)\]",p.stdout):
            if set(ax.split(', '))-allowed:raise RuntimeError('unexpected axiom in '+th)
            reported.add(th)
        if mod=='Result':print(p.stdout.rstrip())
        print('PASS',mod,hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
        checked.add(mod)
    build('Result')
    if set(modules)!=checked:raise RuntimeError('unreferenced Lean module')
    if required-reported:raise RuntimeError('missing axiom reports '+str(required-reported))
    for label,wrong in [
        ('MissingLast','85211 ∉ E43.ex'),
        ('ExtraException','85212 ∈ E43.ex'),
        ('WrongCount','E43.ex.length = 1546'),
        ('BadSmooth','Close.mark 30 85211 = true'),
        ('IllegalRepetition','(Close.bits [3,4]).testBit 6 = true'),
        ('DroppedWitness','(Close.bits [41472]).testBit 85212 = true')]:
        file=cwd/(label+'.lean')
        file.write_text('import Shared\nset_option maxRecDepth 8192\nexample : '+wrong+' := by decide +kernel\n',encoding='utf8')
        p=subprocess.run([lean,'-j','1',file.name],cwd=cwd,env=env,text=True,encoding='utf8',
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=90)
        if p.returncode==0 or 'decide' not in p.stdout or 'false' not in p.stdout.lower():
            raise RuntimeError('unexpected negative control result '+p.stdout[:500])
        print('REJECTED',wrong,flush=True)
print('Clean Lean build and six adverse controls passed in',round(time.monotonic()-start,1),'seconds.')
