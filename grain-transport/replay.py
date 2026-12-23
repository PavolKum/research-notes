"""Reproduce the two controlled CPU studies without a GPU, recordings, or external data."""
from pathlib import Path
import csv, json, math, os, random, shutil, subprocess, tempfile

root=Path(__file__).resolve().parent
def require(test,what):
    if not test: raise RuntimeError(what)

def build(folder,src):
    exe=folder/('trial.exe' if os.name=='nt' else 'trial')
    subprocess.run(['g++','-std=c++20','-O2','-ffp-contract=off',src,'-o',str(exe)],
                   cwd=folder,check=True,timeout=120)
    return exe

def rows(path):
    with path.open(newline='') as stream:
        return list(csv.DictReader(stream))

def score(steps,paths):
    errors={}
    for method in ('present','damped','reconstructed'):
        seq=[r for r in steps if r['set']=='outer' and r['method']==method]
        require(len(seq)==len({(r['id'],r['level']) for r in seq})==3360,'missing or duplicate steps')
        require(sum(float(r['ref_gap_um'])>0.005 for r in seq)==1680,'unbalanced cases')
        errors[method]=sum((float(r['ref_gap_um'])>0.005)!=(float(r['gap_um'])>0.005) for r in seq)
    require(list(errors.values())==[1228,978,222],'onset mismatch')
    def subset(direction,method):
        x=[r for r in paths if r['case']==direction and r['method']==method]
        require(len(x)==len({(r['phase'],r['n'],r['diam_mm'],r['slope'],r['angle']) for r in x})==96,'path coverage')
        return x
    up=subset('up','exact')
    rises=sum(float(r['rise_mm'])>5 for r in up)
    peak=max(float(r['rise_mm']) for r in up)
    require(rises==72 and abs(peak-10.61028)<.001 and all(float(r['detached_s'])==0 for r in up),'rise test')
    require(sum(float(r['detached_s'])>0 for r in subset('down','original'))==8,'reverse test')
    require(all(float(r['detached_s'])==0 for r in subset('down','exact')),'reference test')
    require(all(float(r['detached_s'])>0 for r in subset('release','exact')),'positive control')
    return dict(wrong_of_3360=errors,climbs_over_5mm_of_96=rises,detached_uphill=0,maximum_rise_mm=peak)

def main():
    with tempfile.TemporaryDirectory() as d:
        d=Path(d)
        c=shutil.copytree(root/'contact',d/'contact')
        s=shutil.copytree(root/'slope',d/'slope')
        exe=build(c,'contact_test.cpp')
        for mode in ('checks','matrix'):
            subprocess.run([exe,mode],cwd=c,check=True,timeout=120)
        gen=random.Random(231226183)
        offsets=''.join(' '.join(str(gen.random()) for _ in range(3))+'\n' for _ in range(8))
        subprocess.run([build(s,'study.cpp'),'held'],cwd=s,input=offsets,text=True,check=True,timeout=120)
        steps=rows(c/'steps.csv')
        paths=rows(s/'held_paths.csv')
        print(json.dumps(score(steps,paths),indent=2))
        bad=[r for r in steps if r['set']=='outer']
        try:score(bad[1:],paths)
        except RuntimeError as err:require('missing' in str(err),'wrong control failure')
        else:raise RuntimeError('missing row accepted')
        print('PASS. Incomplete matrix rejected.')

if __name__=='__main__':main()
