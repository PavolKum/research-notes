"""Translate a local graph to Graph.combine applications in topological order.

This is an untrusted proof producer. Each local Boolean premise is checked by
the Lean kernel. No graph parser or numeric parameters are trusted by Lean.
"""
import json
from pathlib import Path


def node_text(v, depth):
    down = sum(row << (17 * i) for i, row in enumerate(v["down"]))
    return f'⟨{v["m"]},{v["i"]-1},{v["m"]-v["i"]},{depth},{down}⟩'


def link_text(v, branch):
    a, b = v["cmp"] if branch == "lt" else v["cmp"][::-1]
    add = v["down"][a] | (1 << a)
    rows = [z | add if x == b or (z >> b) & 1 else z for x, z in enumerate(v["down"])]
    # One bit per dropped position. A mask itself proves nothing.
    high = sum(1 << x for x, z in enumerate(rows) if z.bit_count() >= v["i"])
    low = sum(1 << x for x in range(v["m"])
              if sum((z >> x) & 1 for z in rows) > v["m"]-v["i"])
    indices = sum(x << (5*j) for j, x in enumerate(v[branch][1]))
    return f"⟨{indices},{low},{high}⟩"


def records(graph):
    visited, stack, rows = {}, set(), []

    def walk(k):
        if k in visited:
            return visited[k]
        if k in stack or len(stack) > 29:
            raise ValueError("cycle or excessive depth")
        stack.add(k)
        v = graph["nodes"][k]
        if v["m"] == 1:
            h, args, children = 0, None, ()
        else:
            children = v["lt"][0], v["gt"][0]
            h = max(walk(i) for i in children) + 1
            a, b = v["cmp"]
            args = f'{a} {b} {link_text(v, "lt")} {link_text(v, "gt")}'
        rows.append((k, node_text(v, h), children, args))
        visited[k] = h
        stack.remove(k)
        return h
    walk(graph["root"])
    if len(visited) != len(graph["nodes"]) or graph["root"] != 0:
        raise ValueError("unvisited nodes or incorrect root index")
    return rows


def declarations(rows):
    for k, node, kids, args in rows:
        term = "leaf" if not kids else f"combine g{kids[0]} g{kids[1]} {args} (by decide +kernel)"
        yield f"theorem g{k} : Good {node} := {term}"


def generate(rows, *, complete=True):
    yield "open Graph"
    yield "namespace Certificate"
    yield "set_option autoImplicit false"
    yield from declarations(rows)
    if complete:
        yield "theorem sixthUpper : Selection.Achieves 17 6 29 := finish g0"
        yield "#check sixthUpper"
        yield "#print axioms sixthUpper"
    yield "end Certificate"


def read():
    return json.loads(Path(__file__).with_name("upper.json").read_bytes())


if __name__ == "__main__":
    print("import Upper")
    print(*generate(records(read())), sep="\n")
