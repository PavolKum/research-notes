"""Run from this directory. Use a fresh directory for a full replay."""
from pathlib import Path
import sys
import subprocess
import runpy
units=runpy.run_path(str(Path(__file__).with_name('batch.py')))['units']

def python(script,*args):
    subprocess.run([sys.executable,"-I","-B",script,*args],check=True)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required")
    replay,cover=[str(Path(s).resolve()) for s in sys.argv[1:]]
    python("instance.py","data")
    python("cuts.py","data")
    for batch in range(16):
        names=[name for name,*_ in units(batch)]
        if not all(Path(n+".log").exists() and Path(n+".set").exists() for n in names):
            python("batch.py",replay,"data",str(batch))
    python("compare.py","data")
    subprocess.run([cover,"data"],check=True)
