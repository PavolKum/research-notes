"""Verify files in the complete local distribution before replaying the studies."""
import hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
seen=set()
for line in (root/'SHA256SUMS').read_text('ascii').splitlines():
    digest,name=line.split('  ',1)
    target=(root/name).resolve()
    if not target.is_relative_to(root) or name in seen:
        raise ValueError(f'Unexpected path {name}')
    seen.add(name)
    h=hashlib.sha256()
    with target.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''):
            h.update(block)
    if h.hexdigest()!=digest:
        raise ValueError(f'File mismatch: {name}')
if not {'smooth-sums/Result.lean','smooth-sums/exceptions.txt','smooth-sums/four-thirds.pdf','selection-17/lower/six.gz','g12/case26/replay.cpp','g12/case27/replay.cpp'}<=seen:
    raise ValueError('Incomplete manifest')
print('PASS',len(seen),'payload files')
