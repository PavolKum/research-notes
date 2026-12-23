"""Rebuild projections independently of standalone.py, using only the archived generators and input."""
import ast
from collections import Counter
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
source = Path("standalone.py").read_text()
assign, = [a for a in ast.parse(source).body
           if isinstance(a, ast.Assign) and getattr(a.targets[0], "id", None) == "matrices"]
matrices = ast.literal_eval(assign.value)
assert len(matrices) == 3 and all(len(m) == 7 for m in matrices)

def linear(m):
    images = [0]
    for row in reversed(m):
        images += [row ^ x for x in images]
    assert sorted(images) == list(range(128))
    return images

transforms = list(map(linear, matrices))

def extend(spaces):
    larger = set()
    for space in spaces:
        for x in range(1, 128):
            coset = [x ^ y for y in space]
            if x == min(coset):
                larger.add(tuple(sorted((*space, *coset))))
    return larger

def orbits(spaces):
    seen = set()
    for space in sorted(spaces):
        if space in seen:
            continue
        group = [space]
        seen.add(space)
        for u in group:
            for transform in transforms:
                v = tuple(sorted(transform[x] for x in u))
                if v not in seen:
                    assert v in spaces
                    seen.add(v)
                    group.append(v)
        yield group
    assert seen == spaces

lines = extend(extend({(0,)}))
planes = extend(lines)
assert (len(lines), len(planes)) == (2667, 11811)
ordered = sorted(orbits(lines), key=lambda group: len(group) != 12)
n = sum(len(group) == 12 for group in ordered)
assert n == 214
row = {line: i for i, group in enumerate(ordered) for line in group}

def incidence(plane):
    return {(0, a, b, a ^ b) for a in plane[1:] for b in plane[1:] if a < b < (a ^ b)}

short, full = [], {}
plane_column = {}
for group in orbits(planes):
    footprint = set().union(*(incidence(t) for t in group))
    if len(footprint) != 7 * len(group):
        continue
    rows = {row[line] for line in footprint}
    assert sum(len(ordered[q]) for q in rows) == len(footprint)
    for t in group:
        plane_column[t] = len(full) + len(short)
    if len(group) == 12:
        assert len(rows) == 7 and max(rows) < n
        full[len(full) + len(short)] = rows
    else:
        short.append((len(group), sum(1 << q for q in rows)))
assert len(full) == 718
assert Counter(k for k, _ in short) == {1:2, 3:8, 4:7, 6:12}
with Path("independent.in").open() as f:
    def numbers():
        return list(map(int, f.readline().split()))
    for i, rows in full.items():
        j, tag, *listed = numbers()
        assert i == j and sorted(rows) == sorted(listed)
    cats = numbers()
    perms = [numbers() for _ in range(8)]
    count, *roots = numbers()

special = [q for q in range(n) if cats[q] <= 2]
assert len(special) == 37
families = [(0, 0, ())]
for index, (value, blocked) in enumerate(short):
    families.extend([(s + value, t | blocked, ids + (index,)) for s,t,ids in families if not t & blocked])
retained = [t & ((1 << n) - 1) for s,t,_ in families if s >= 22]
masks = set(retained)
projections = {sum(1 << i for i, r in enumerate(special) if m >> r & 1) for m in masks}
assert (len(families), len(retained), len(masks), len(projections)) == (41700, 20176, 6696, 1848)
print("all families, retained, masks, projections", len(families), len(retained), len(masks), len(projections))

def minimal(items):
    keep = set()
    for mask in sorted(items, key=int.bit_count):
        if not any((mask & old) == old for old in keep):
            keep.add(mask)
    return keep

def action(rows):
    signatures = [tuple(i for i, group in enumerate(full.values()) if r in group) for r in rows]
    lookup = {s: i for i, s in enumerate(signatures)}
    assert len(lookup) == len(rows)
    return [[lookup[tuple(sorted(p[i] for i in s))] for s in signatures] for p in perms]

def images(mask, actions):
    return {sum(1 << r for i, r in enumerate(a) if (mask >> i) & 1) for a in actions}

small = minimal(projections)
act = action(special)
orbits_of_roots = [images(mask, act) for mask in roots]
assert set().union(*orbits_of_roots) == small
assert sum(map(len, orbits_of_roots)) == len(small) == 264
assert count == len(roots) == 54 and Counter(map(int.bit_count, roots)) == {5:42, 6:12}
print("minimal projections", len(small), "representatives", len(roots), "sizes", Counter(map(int.bit_count, roots)))

def compose(left, right):
    return tuple(left[x] for x in right)

identity = tuple(range(128))
G = [identity]
for g in G:
    for matrix in transforms:
        other = compose(matrix, g)
        if other not in G:
            G.append(other)
assert len(G) == 12

def order(g):
    h = identity
    for i in range(1,13):
        h = compose(g, h)
        if h == identity:
            return i
    raise ValueError("outside G")

def automorphisms():
    choices = [[g for g in G if order(g) == order(tuple(t))] for t in transforms]
    for replacements in product(*choices):
        phi = {identity: identity}
        for g in G:
            for t, u in zip(transforms, replacements):
                phi.setdefault(compose(t, g), compose(u, phi[g]))
        if len(set(phi.values())) == 12 and all(compose(u, phi[g]) == phi[compose(t, g)]
                for g in G for t, u in zip(transforms, replacements)):
            yield phi

def linear_extension(phi, b):
    # A conjugating map J taking 16 to b must take g(16) to phi(g)(b).
    table = {0:0}
    for g in G:
        x,y = g[16], phi[g][b]
        if x in table:
            if y != table[x]:
                return
        elif y in table.values():
            return
        else:
            table.update({x ^ i: y ^ j for i, j in table.items()})
    assert len(table) == len(set(table.values())) == 128
    J = tuple(table[i] for i in range(128))
    assert all(compose(J,g) == compose(phi[g],J) for g in G)
    return J

autos = list(automorphisms())
normal = {J for phi in autos for b in range(1,128) if (J := linear_extension(phi,b))}
assert len(normal) == 96
representatives = {}
for plane,j in plane_column.items():
    representatives.setdefault(j, plane)
columns = {tuple(plane_column[tuple(sorted(J[x] for x in plane))]
                 for plane in representatives.values()) for J in normal}
assert len(columns) == 8
full_id = {j:i for i,j in enumerate(full)}
assert {tuple(full_id[p[j]] for j in full) for p in columns} == set(map(tuple, perms))
short_id = {j:i for i,j in enumerate(j for j in representatives if j not in full)}
short_perms = [tuple(short_id[p[j]] for j in short_id) for p in columns]
representative_families = {min(tuple(sorted(p[i] for i in ids)) for p in short_perms)
                           for s,_,ids in families if s >= 22}
assert len(representative_families) == 3092
print("group size, automorphisms, normalizer, induced permutations, family classes",
      len(G),len(autos),len(normal),len(columns),len(representative_families))
line_actions = {tuple(row[tuple(sorted(J[x] for x in group[0]))] for group in ordered[:n]) for J in normal}
assert all(sorted(p) == list(range(n)) for p in line_actions)

def classes(items):
    remaining = set(items)
    num = 0
    while remaining:
        eq = images(next(iter(remaining)), line_actions)
        assert eq <= remaining
        remaining -= eq
        num += 1
    return num

small_masks = minimal(masks)
mask_count, small_count = classes(masks), classes(small_masks)
print("line actions, mask classes, minimal masks, minimal mask classes",
      len(line_actions),mask_count,len(small_masks),small_count)
assert (mask_count, small_count) == (1032,494)
