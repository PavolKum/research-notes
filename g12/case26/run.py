"""Reproduce the 34 intervals. Existing outputs are checked before reuse."""
import json
from pathlib import Path
import subprocess
import sys

def validate(row,text):
    lines=text.splitlines()
    mode=row["k"]
    k=row["f" if mode=="low" else "x"]
    header=["finished",mode,str(k),str(row["start"]),str(row["stop"])]
    last=lines[-1].split()
    if last[:5]!=header:raise ValueError("wrong interval")
    data=last[5:last.index("sec")]
    expected={key:v for key,v in row.items() if key not in ("file","start","stop","f","k","x")}
    if len(data)!=2*len(expected) or {a:int(b) for a,b in zip(data[::2],data[1::2])}!=expected:
        raise ValueError(f"counter mismatch in {row['file']}")
    if expected["full"]!=0:raise ValueError("candidate reported")
    if mode=="high":
        ids=[int(l.split()[0]) for l in lines[:-1]]
        if ids!=list(range(row["start"],row["stop"])):raise ValueError("missing root")
        if sum(int(l.split()[2]) for l in lines[:-1])!=expected["roots"]:
            raise ValueError("incorrect root count")

def main():
    if not __debug__:raise SystemExit("Assertions required")
    exe=Path(sys.argv[1]).resolve()
    rows=json.loads(Path("second.json").read_text())
    if len(rows)!=34:raise ValueError("wrong number of intervals")
    for script in ("standalone.py","projections.py"):
        subprocess.run([sys.executable,"-I","-B",script],check=True)
    subprocess.run([str(exe),"test"],check=True)
    for row in rows:
        mode=row["k"]
        k=row["f" if mode=="low" else "x"]
        dest=Path(row["file"])
        if dest.name!=str(dest) or dest.name!=f"check_{mode}_{k}_{row['start']}.log":
            raise ValueError("bad output name")
        if not dest.exists():
            args=[str(exe),mode,str(k),str(row["start"]),str(row["stop"]),str(int(mode=="low"))]
            out=subprocess.run(args,check=True,stdout=subprocess.PIPE,text=True,timeout=100)
            validate(row,out.stdout)
            with dest.open("x") as f:f.write(out.stdout)
        validate(row,dest.read_text())
        print("checked",dest,flush=True)
    subprocess.run([sys.executable,"-I","-B","readback.py"],check=True)

if __name__=="__main__":main()
