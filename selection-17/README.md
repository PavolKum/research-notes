# Selecting the sixth smallest of 17 distinct keys

**Claim.** An adaptive deterministic algorithm that must identify the sixth smallest of 17 distinct keys using only pair comparisons needs exactly 29 comparisons in the worst case. The same holds for rank 12 by reversing the order. The median has rank 9 and is a different problem.

## The argument

[Cremer, Theorem 3 and Table 2](https://arxiv.org/pdf/2610.18740#page=2) gives an algorithm using at most 29 comparisons and lists the interval 28–29. This note addresses the lower endpoint. It makes no claim to the first strategy or to the first use of the inequality.

Write Vₖ(n) for the minimum worst-case cost. For n ≥ 5 and 2 ≤ k ≤ n−2, a classical adversary inequality gives

    Vₖ(n) ≥ min(2 + Vₖ(n−1), 3 + Vₖ₋₁(n−1), 3 + Vₖ(n−2)).

The shortest check using [Dörrer et al., Table 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol338-sea2025/LIPIcs.SEA.2025.16/LIPIcs.SEA.2025.16.pdf#page=12) is

    V₆(17) ≥ min(2 + 27, 3 + 26, 3 + 26) = 29.

The [full argument](lower/PROOF.md) also gives a route using only inputs through 15 keys. One delicate step is worth isolating. In the four-key component a < b, a < c < d, fixing b alone as the maximum leaves a sorted triple. Reconstructing that triple from arbitrary keys can cost three comparisons. Instead fix b and d as the two greatest. Rebuilding the remaining pair takes one comparison. This saves three comparisons, counting the current question, and gives the third term in the minimum. We do not claim a new recurrence.

## Proof boundary

| Statement | Evidence |
|---|---|
| 29 suffice | [2,442-node strategy](lean/upper.json), executable independent checker and Lean proof of both branches |
| The three smaller exclusions imply that 28 cannot suffice | [Lean theorem Result.sixth](lean/Result.lean) and [proof on paper](lower/PROOF.md) |
| V₅(14) ≥ 23, V₄(15) ≥ 23, V₆(15) ≥ 26 | Exhaustive exclusion trees with separate [C#](lower/verify.cs) and [C++](lower/second.cpp) readers |

The three numerical inputs are parameters in Lean. The accompanying finite proofs discharge them outside Lean. The two readers share a file format, a citation ordering and the mathematical rules. The C++ reader uses a different representation for cached orders and a different method of counting ideals from the C# reader. A reader bug or a flaw in the shared rules remains possible. See [rules](lower/METHOD.md) and [certificate format](lower/FORMAT.md).

## Reproduce

From this directory in PowerShell 7, with Python 3.10+, Lean 4.24.0 and .NET 8 SDK. Tested on Windows with Python 3.14 and .NET SDK 8.0.428, runtime 8.0.34. Use only a fresh copy. The large certificate belongs in `lower/six.gz`. The complete local verification archive includes it. A source-only checkout must generate or obtain it before verification.

```powershell
python -I -B lean/recheck.py --lean lean
if ($LASTEXITCODE) { throw 'Lean replay failed' }
Set-Location lower
pwsh -NoProfile -File ./check.ps1
if ($LASTEXITCODE) { throw 'Exclusion check failed' }
```

The first command regenerates the proof terms from the graph, checks them against the supplied files, runs a separate graph checker and negative controls, and compiles the modules using only Std. Expect 64 standard-axiom reports, including the theorem signatures. The second command compiles the verifier, checks one small control and all three exclusions, and tests 16 deliberately invalid claims. The largest proof has 99,911,534 visits and 18,263,311 stored states.

For a second implementation, from `lower` with GCC and zlib available, run

```powershell
g++ -std=c++20 -O3 -march=native -Wall -Wextra second.cpp -lz -o second.exe
if ($LASTEXITCODE) { throw 'Compile failed' }
python -I -B second_test.py ./second.exe
```

Both replay paths reject all 16 adverse controls. The three exclusion files were also regenerated from empty search state and matched byte for byte on the test machine. Compression differences across platforms can affect the byte comparison. See [provenance](../PRIORITY.md).
