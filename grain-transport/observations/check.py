"""Recount the published aggregate measurements. No solver or private inputs."""
import csv
from pathlib import Path
from statistics import mean,stdev

def rows(name,count):
    with Path(__file__).with_name(name).open(newline='') as stream:
        data=list(csv.DictReader(stream))
    if len(data)!=count or len({tuple(r.values()) for r in data})!=count:
        raise ValueError(f'Unexpected trial count for {name}')
    return data

def timing(name,count,variant):
    a=rows(name,count)
    old=[float(r['baseline_s']) for r in a]
    new=[float(r[variant]) for r in a]
    gain=[x-y for x,y in zip(old,new)]
    print(name, f'{sum(old):.2f} to {sum(new):.2f} s, {100*sum(gain)/sum(old):.2f}% shorter',
          f'mean paired difference {mean(gain):.3f} s, SD {stdev(gain):.3f} s')

d=rows('deposition.csv',22)
if sum(int(r['grains']) for r in d)!=13222 or sum(int(r['over_5mm']) for r in d)!=0:
    raise ValueError('Check grain counts')
print('Peak centre share (%)',max(float(r['centre_pct']) for r in d))
print('Largest recorded clearance (micrometres)',1000*max(float(r['max_clearance_mm']) for r in d))
print('Dye checks passed',sum(int(r['dye_pass']) for r in d))
timing('iterations.csv',3,'preview_s')
timing('cache.csv',6,'cached_s')
