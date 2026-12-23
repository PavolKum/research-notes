"""Tests for check.py. All certificate mutations and concrete inputs stay in memory."""

from collections import Counter, deque
from graphlib import TopologicalSorter
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check


EXPECTED = "6f5eb71cfc2e200b48ab34ae1181ce0347b7991f1579ab617df8cb3f50472317"


def test(ok, why):
    if not ok:
        raise RuntimeError(f"CONTROL FAILURE: {why}")


def encode(doc):
    return json.dumps(doc, separators=(",", ":")).encode("ascii")


def mutations(raw):
    # This fixture has records in ID order. Start each edit from a fresh parse.
    d = json.loads(raw)
    nodes = d["nodes"]
    test(all(v["id"] == j for j, v in enumerate(nodes)), "fixture ID order")
    yield "duplicate member", "duplicate-key", b'{"n":17,' + raw[1:]
    yield "float instead of integer", "number", raw.replace(b'"n":17', b'"n":17.0', 1)
    yield "non-JSON constant", "number", raw.replace(b'"n":17', b'"n":NaN', 1)

    for name, tag, field, value in [
        ("foreign format", "format", "format", "other"),
        ("wrong key count", "target", "n", 16),
        ("median header", "target", "i", 9),
        ("bound too tight", "depth", "claimed_worst_case", 28),
        ("relax budget", "budget", "claimed_worst_case", 30),
        ("boolean root", "root-id", "root", False),
        ("start at constrained node", "root", "root", 1),
    ]:
        yield name, tag, encode({**d, field: value})

    for name, tag, j, field, value in [
        ("rank 9 at root", "root", 0, "i", 9),
        ("repeated ID", "duplicate-id", 1, "id", 0),
        ("negative mask", "masks", 1, "down", [-1] + [0] * 16),
        ("bit outside state", "masks", 28, "down", [4, 0]),
        ("boolean mask", "masks", 29, "down", [False]),
        ("cyclic relation", "strict", 28, "down", [2, 1]),
        ("missing transitive fact", "closure", 26, "down", [16, 8, 2, 0, 0]),
        ("self comparison", "incomparable", 0, "cmp", [1, 1]),
        ("known comparison", "incomparable", 1, "cmp", [2, 15]),
        ("invalid comparison label", "comparison", 0, "cmp", [-1, 2]),
        ("missing child record", "edge", 0, "gt", [len(nodes), list(range(17))]),
        ("cycle via gt", "cycle", 0, "gt", [0, list(range(17))]),
        ("short map", "map-size", 28, "lt", [29, []]),
        ("bad parent label", "map-range", 28, "gt", [29, [2]]),
        ("same key twice", "map-injection", 27, "lt", [28, [1, 1]]),
        ("lt uses gt labels", "projection", 0, "lt", nodes[0]["gt"]),
        ("gt uses lt labels", "projection", 0, "gt", nodes[0]["lt"]),
        ("wrong rank after dropping", "rank-transfer", 22, "i", 6),
        ("wrong nonterminal subset lt", "lost-target", 31, "lt", [32, [2, 0]]),
        ("wrong nonterminal subset gt", "lost-target", 31, "gt", [32, [0, 2]]),
        ("wrong singleton lt", "lost-target", 28, "lt", [29, [1]]),
        ("wrong singleton gt", "lost-target", 28, "gt", [29, [0]]),
        ("wrong singleton from three", "lost-target", 27, "gt", [29, [0]]),
        ("impossible leaf rank", "rank", 29, "i", 2),
        ("pretend leaf compares", "leaf", 29, "cmp", [0, 0]),
    ]:
        edited = json.loads(raw)
        edited["nodes"][j][field] = value
        yield name, tag, encode(edited)

    edited = json.loads(raw)
    del edited["nodes"][0]["gt"]
    yield "one-sided node", "internal", encode(edited)
    edited = json.loads(raw)
    for field in ("cmp", "lt", "gt"):
        del edited["nodes"][28][field]
    yield "premature stop", "internal", encode(edited)
    edited = json.loads(raw)
    edited["nodes"].append({**nodes[29], "id": len(nodes)})
    yield "unreachable extra leaf", "unreachable", encode(edited)
    edited = json.loads(raw)
    edited["root"] = len(nodes)
    edited["nodes"].append({**nodes[0], "id": len(nodes),
                            "lt": [0, list(range(17))], "gt": [0, list(range(17))]})
    yield "insert extra comparison above root", "depth", encode(edited)


def positive(raw):
    out, err = StringIO(), StringIO()
    rc = check.run(raw, out, err)
    test(rc == 0 and not err.getvalue(), "valid input rejected " + err.getvalue())
    result = json.loads(out.getvalue())
    test(result["verdict"] == "PASS", "no success verdict")
    return result


def negative(raw):
    failures = {}
    for name, tag, changed in mutations(raw):
        test(changed != raw and name not in failures, name)
        out, err = StringIO(), StringIO()
        rc = check.run(changed, out, err)
        diagnostic = err.getvalue().strip()
        test(rc == 1 and not out.getvalue() and diagnostic.startswith(f"FAIL [{tag}] "),
             f"{name}, expected [{tag}], got status {rc}, diagnostic {diagnostic!r}")
        failures[name] = {"return_code": rc, "stderr": diagnostic}
    test(len(failures) == 39, "missing negative control")
    return failures


def replay(nodes, values):
    """Run on real values, checking the answer at every visited state by sorting."""
    test(sorted(values) == list(range(1, 18)), "input values")
    trace = []
    current = 0
    active = list(range(17))
    while True:
        v = nodes[current]
        test(len(active) == v["m"] == len(set(active)), "active labels")
        ordered = sorted(active, key=values.__getitem__)
        test(values[ordered[v["i"] - 1]] == 6, f"rank changed at {current}")
        if "cmp" not in v:
            test(len(active) == 1 and values[active[0]] == 6, "leaf label")
            return trace
        test(len(trace) < 29, "over budget")
        x, y = [active[j] for j in v["cmp"]]
        side = "gt" if values[x] > values[y] else "lt"
        child, old = v[side]
        trace.append([current, x, side, y, child])
        active = [active[k] for k in old]
        current = child


def exercise(raw, result):
    """For every arc, construct a concrete order forcing a prefix through it."""
    nodes = json.loads(raw)["nodes"]
    witness = result["longest_run"]
    steps = replay(nodes, witness["values_by_original_label"])
    test(steps == witness["steps_node_left_outcome_right_child"] and len(steps) == 29,
         "saved witness mismatch")

    # Carry one way of reaching each source. Order constraints use original IDs.
    todo = deque([(0, tuple(range(17)), ())])
    visited = {0}
    forced = set()
    inputs = set()
    depths = Counter()
    while todo:
        key, labels, prefix = todo.popleft()
        v = nodes[key]
        if "cmp" not in v:
            continue
        a, b = [labels[j] for j in v["cmp"]]
        for side, small, large in (("lt", a, b), ("gt", b, a)):
            chain = prefix + ((small, large),)
            constraints = TopologicalSorter({x: () for x in range(17)})
            for lo, hi in chain:
                constraints.add(hi, lo)
            values = [None] * 17
            for rank, x in enumerate(constraints.static_order(), 1):
                values[x] = rank
            trace = replay(nodes, values)
            test(len(trace) >= len(chain), "early stop in forced run")
            arc = trace[len(prefix)]
            test((arc[0], arc[2]) == (key, side), f"missed {key} {side}")
            forced.add((key, side))
            inputs.add(tuple(values))
            depths[len(trace)] += 1
            child, old = v[side]
            if child not in visited:
                visited.add(child)
                todo.append((child, tuple(labels[j] for j in old), chain))
    test(len(visited) == 2442 and len(forced) == 4882, "arc coverage")
    return {"arcs_forced": len(forced), "distinct_inputs": len(inputs),
            "replay_depths": dict(sorted(depths.items())), "saved_witness_replayed": True}


def main():
    raw = check.CERT.read_bytes()
    test(sha256(raw).hexdigest() == EXPECTED, "input differs from the specified fixture")
    result = positive(raw)
    histogram = result["paths_by_depth"]
    test(sum(n << (29 - int(d)) for d, n in histogram.items()) == 1 << 29,
         "binary tree Kraft sum")
    # Positive control with a different digest and a different traversal order.
    other = json.loads(raw)
    root = other["nodes"][0]
    root["cmp"].reverse()
    root["lt"], root["gt"] = root["gt"], root["lt"]
    other["nodes"].reverse()
    variant = positive(encode(other))
    test(variant["sha256"] != EXPECTED and variant["paths_by_depth"] == histogram,
         "equivalent representation")
    runs = exercise(raw, result)
    failures = negative(raw)
    print(json.dumps({"tests": "PASS", "sha256": EXPECTED,
                      "original_and_equivalent_graph_accepted": True,
                      "kraft_sum_is_one": True, "concrete_runs": runs,
                      "mutations_rejected": len(failures), "rejections": failures},
                     indent=2))


if __name__ == "__main__":
    main()
