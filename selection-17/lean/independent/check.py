"""Independent check of a singleton-leaf selection DAG for V_6(17). Python 3.10+."""

from collections import Counter, deque
from hashlib import sha256
import json
from pathlib import Path
import sys


N, K, LIMIT = 17, 6, 29
FORMAT = "opus-upper selection certificate v1"
CERT = Path(__file__).resolve().parents[1] / "upper.json"
SIDES = ("lt", "gt")
BASE = {"id", "m", "i", "down"}
INTERNAL = BASE | {"cmp", *SIDES}


class Invalid(Exception):
    """The tag identifies a specific failed check, also used by the controls."""


def need(condition, tag, where):
    if not condition:
        raise Invalid(f"[{tag}] {where}")


def unique_object(items):
    result = {}
    for key, value in items:
        need(key not in result, "duplicate-key", repr(key))
        result[key] = value
    return result


def noninteger(token):
    raise Invalid(f"[number] unexpected numeric token {token!r}")


def integer(x, start, stop):
    # JSON true/false are never integers here.
    return type(x) is int and start <= x < stop


def vector(x, length):
    return type(x) is list and len(x) == length


def close(rows, m):
    """Predecessor sets by transitive closure, using one intermediate at a time."""
    below = [{x for x in range(m) if row & (1 << x)} for row in rows]
    for pivot in range(m):
        for ancestors in below:
            if pivot in ancestors:
                ancestors.update(below[pivot])
    return below


def validate(doc):
    need(type(doc) is dict and set(doc) ==
         {"format", "n", "i", "claimed_worst_case", "root", "nodes"},
         "header", "unexpected fields or type")
    need(doc["format"] == FORMAT, "format", "unknown version")
    need(integer(doc["n"], N, N + 1) and integer(doc["i"], K, K + 1),
         "target", "require 17 keys and one-based rank 6")
    need(integer(doc["claimed_worst_case"], 0, LIMIT + 1),
         "budget", "comparison claim outside 0..29")
    records = doc["nodes"]
    need(type(records) is list and records, "nodes", "empty or malformed")
    size = len(records)
    nodes = {}
    for index, v in enumerate(records):
        need(type(v) is dict and integer(v.get("id"), 0, size),
             "id", f"record {index}")
        key = v["id"]
        need(key not in nodes, "duplicate-id", f"node {key}")
        nodes[key] = v
        at = f"node {key}"
        m = v.get("m")
        need(integer(m, 1, N + 1), "size", at)
        need(integer(v.get("i"), 1, m + 1), "rank", at)
        if m == 1:
            need(set(v) == BASE, "leaf", at)
        else:
            need(set(v) == INTERNAL, "internal", at)
        down = v["down"]
        need(vector(down, m) and all(integer(r, 0, 1 << m) for r in down),
             "masks", at)
        below = close(down, m)
        for j, row in enumerate(below):
            need(j not in row, "strict", f"{at} label {j}")
            need(len(row) == down[j].bit_count(), "closure", f"{at} label {j}")
        if m > 1:
            pair = v["cmp"]
            need(vector(pair, 2) and all(integer(x, 0, m) for x in pair),
                 "comparison", at)
            a, b = pair
            need(a != b and a not in below[b] and b not in below[a],
                 "incomparable", at)

    root = doc["root"]
    need(integer(root, 0, size), "root-id", "missing root")
    r = nodes[root]
    need((r["m"], r["i"]) == (N, K) and not any(r["down"]),
         "root", "expected unconstrained 17 keys at rank 6")

    successors = [[] for _ in records]
    for key, v in nodes.items():
        if v["m"] == 1:
            continue
        for side in SIDES:
            edge = v[side]
            at = f"node {key} {side}"
            need(vector(edge, 2) and integer(edge[0], 0, size), "edge", at)
            child, labels = edge
            need(vector(labels, nodes[child]["m"]), "map-size", at)
            need(all(integer(x, 0, v["m"]) for x in labels), "map-range", at)
            need(len(labels) == len(set(labels)), "map-injection", at)
            successors[key].append(child)  # Keep both arcs even if IDs agree.
    return nodes, successors


def topology(root, successors):
    seen = {root}
    todo = [root]
    while todo:
        for child in successors[todo.pop()]:
            if child not in seen:
                todo.append(child)
                seen.add(child)
    need(len(seen) == len(successors), "unreachable",
         f"reached {len(seen)} of {len(successors)} nodes")

    degree = Counter(c for pair in successors for c in pair)
    ready = deque(k for k in range(len(successors)) if degree[k] == 0)
    order = []
    while ready:
        key = ready.popleft()
        order.append(key)
        for child in successors[key]:
            degree[child] -= 1
            if degree[child] == 0:
                ready.append(child)
    need(len(order) == len(successors), "cycle", "DAG sort failed")
    return order


def check_edge(v, side, child):
    """Prove projection of the order and preservation of the answer separately."""
    at = f"node {v['id']} {side} -> {child['id']}"
    a, b = v["cmp"]
    lo, hi = (a, b) if side == "lt" else (b, a)
    rows = v["down"].copy()
    rows[hi] |= 1 << lo
    below = close(rows, v["m"])
    labels = v[side][1]  # child label j denotes current label labels[j].
    kept = set(labels)
    for j, x in enumerate(labels):
        inherited = below[x] & kept
        stated = {y for k, y in enumerate(labels) if child["down"][j] & (1 << k)}
        need(inherited == stated, "projection",
             f"{at} child label {j}: expected {sorted(inherited)}, got {sorted(stated)}")

    # Use the direct constraints, not the child's order or a deletion rule.
    # After t rounds layer contains exactly the t-element linear-extension
    # prefixes (forgetting the order within a prefix). All further choices
    # depend only on membership. Every minimal next label can be completed.
    choices = [(1 << j, row) for j, row in enumerate(rows)]
    layer = {0}
    for _ in range(v["i"] - 1):
        layer = {used | bit for used in layer for bit, deps in choices
                 if not (used & bit) and not (deps & ~used)}
    need(layer, "prefix", f"{at} no prefix")
    keep_bits = sum(1 << x for x in kept)
    cuts = candidates = 0
    for used in layer:
        possible = 0
        for bit, deps in choices:
            if not (used & bit) and not (deps & ~used):
                possible |= bit
        need(possible, "prefix", f"{at} stuck at {used:#x}")
        missing = possible & ~keep_bits
        need(not missing, "lost-target",
             f"{at} prefix {used:#x} omitted possible answer mask {missing:#x}")
        new_rank = 1 + (used & keep_bits).bit_count()
        need(new_rank == child["i"], "rank-transfer",
             f"{at} prefix {used:#x} needs rank {new_rank}, got {child['i']}")
        candidates |= possible
        cuts += possible.bit_count()
    return len(layer), cuts, len(kept) - candidates.bit_count()


def depths(doc, successors, order):
    """Count outcome strings, not linear extensions. Also compute longest suffixes."""
    paths = [Counter() for _ in successors]
    paths[doc["root"]][0] = 1
    leaves = Counter()
    for key in order:
        if not successors[key]:
            leaves.update(paths[key])
        for child in successors[key]:
            for d, count in paths[key].items():
                paths[child][d + 1] += count
    height = {}
    for key in reversed(order):
        height[key] = max((1 + height[c] for c in successors[key]), default=0)
    need(leaves and max(leaves) == height[doc["root"]], "paths", "depth mismatch")
    need(max(leaves) == doc["claimed_worst_case"] and max(leaves) <= LIMIT,
         "depth", f"observed {max(leaves)}, claimed {doc['claimed_worst_case']}")
    return leaves, height


def witness(root, nodes, height):
    """Construct an original total order for one longest path, then run it."""
    key = root
    names = list(range(N))
    required = [set() for _ in names]
    trace = []
    while height[key]:
        v = nodes[key]
        side = next(s for s in SIDES if height[v[s][0]] == height[key] - 1)
        left, right = (names[j] for j in v["cmp"])
        lo, hi = (left, right) if side == "lt" else (right, left)
        required[hi].add(lo)
        child, labels = v[side]
        trace.append([key, left, side, right, child])
        names = [names[x] for x in labels]
        key = child

    original = []
    remaining = set(range(N))
    while remaining:
        ready = [x for x in remaining if not (required[x] & remaining)]
        need(ready, "witness", "inconsistent comparisons")
        x = min(ready)
        original.append(x)
        remaining.remove(x)

    # Replay with actual distinct values increasing from 1 to 17.
    values = [original.index(j) + 1 for j in range(N)]
    active = values.copy()
    key = root
    for step in trace:
        v = nodes[key]
        need(sorted(active)[v["i"] - 1] == K, "witness", f"target at {key}")
        x, y = (active[j] for j in v["cmp"])
        actual = "lt" if x < y else "gt"
        child, labels = v[actual]
        need(step == [key, values.index(x), actual, values.index(y), child],
             "witness", f"branch at {key}")
        active = [active[j] for j in labels]
        key = child
    need(active == [K] and nodes[key]["m"] == 1, "witness", f"leaf {key}")
    return {"values_by_original_label": values, "leaf": key,
            "steps_node_left_outcome_right_child": trace,
            "answer_label": values.index(K), "median_label": values.index(9)}


def verify(raw):
    doc = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                     parse_float=noninteger, parse_constant=noninteger)
    nodes, successors = validate(doc)
    root = doc["root"]
    order = topology(root, successors)
    lengths, height = depths(doc, successors, order)
    edges = Counter()
    leaves = []
    decreases = Counter()
    prefixes = cuts = extras = shared = 0
    for key in order:
        branches = successors[key]
        if not branches:
            leaves.append(key)
            continue
        v = nodes[key]
        shared += int(branches[0] == branches[1])
        for side in SIDES:
            child = nodes[v[side][0]]
            p, c, extra = check_edge(v, side, child)
            prefixes += p
            cuts += c
            extras += extra
            edges[side] += 1
            decreases[v["m"] - child["m"]] += 1
    need(edges["lt"] == edges["gt"] == len(nodes) - len(leaves) > 0,
         "coverage", "incomplete outcome checks")
    return {
        "verdict": "PASS", "sha256": sha256(raw).hexdigest(),
        "bytes": len(raw), "n": N, "rank": K, "root": root,
        "nodes": len(nodes), "reachable": len(order), "leaf_ids": leaves,
        "edges": dict(edges), "both_arcs_to_same_id": shared,
        "edges_by_number_discarded": dict(sorted(decreases.items())),
        "prefix_sets_across_edges": prefixes, "prefix_answer_pairs": cuts,
        "extra_non_candidates_retained_across_edges": extras,
        "min_depth": min(lengths), "max_depth": max(lengths),
        "paths_by_depth": dict(sorted(lengths.items())),
        "outcome_paths": sum(lengths.values()),
        "longest_run": witness(root, nodes, height)
    }


def run(raw, out, err):
    try:
        result = verify(raw)
    except (Invalid, ValueError, RecursionError) as exc:
        print(f"FAIL {exc}", file=err)
        return 1
    print(json.dumps(result, indent=2), file=out)
    return 0


def main(args):
    if len(args) > 1:
        print("usage: python check.py [certificate.json]", file=sys.stderr)
        return 2
    try:
        raw = (Path(args[0]) if args else CERT).read_bytes()
    except OSError as exc:
        print(f"FAIL input: {exc}", file=sys.stderr)
        return 1
    return run(raw, sys.stdout, sys.stderr)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
