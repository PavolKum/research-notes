"""Tiny invalid adversary transcripts. None are accepted as evidence."""
from pathlib import Path
import gzip

out=Path('tests')
out.mkdir(exist_ok=True)
real=gzip.decompress(Path('six-small.gz').read_bytes())
assert real[:5]==bytes([83,49,6,3,7])
def emit(name,data):
    p=out/(name+'.bad')
    p.write_bytes(gzip.compress(data,mtime=0))

emit("six-missing-move",real[:-3]+real[-1:])
emit("six-no-claim",real[:7]+bytes([0])+real[19:])
emit("six-uncited",real[:5]+bytes([2]))
emit("six-weak-count",real[:5]+bytes([3]))
emit("six-truncated",real[:-1])
emit("six-self",real[:6]+bytes([0x55])+real[7:])
emit("six-invalid-low",real[:8]+bytes([240,1,0,0,0,0,254,254]))
emit("six-invalid-high",real[:8]+bytes([240,0,0,32,0,0,254,254]))
emit("six-skipped",real[:5]+bytes([5,255]))
emit("six-larger-budget",real[:4]+bytes([8])+real[5:])
emit("six-trailing",real+b'X')

# Supply the checker the expected new header as well as a changed file
# header. Rejection must occur within the proof, not at a header mismatch
# or an end-of-file check.
for name in ['five','four','six']:
    with gzip.open(name+'.gz','rb') as f:
        prefix=bytearray(f.read(65536))
    prefix[4]+=1
    emit(name+'-retagged',prefix)
print("Created 14 negative fixtures.")
