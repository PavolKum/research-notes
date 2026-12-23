# A symmetry restriction for binary plane packings

**Claim for review.** Let C consist of three-dimensional subspaces of the seven-dimensional vector space over the two-element field. Two members may intersect in at most one vector dimension. If C is invariant under the group G₁₂,₁ of [Heinlein et al., Appendix B](https://arxiv.org/pdf/1708.06224#page=16), then |C| ≤ 333.

**Consequence.** Theorem 1 and Appendix A in that paper leave at most 12 automorphisms for a packing of at least 334 planes and a single conjugacy class of order 12. They exclude order 10 and list no order 11. The claim therefore lowers that ceiling to **nine**. Conjugation is just a linear change of coordinates and preserves line intersections. The unrestricted existence of 334 remains open in this work. We do not show that 333 can be attained with this symmetry.

## What is counted

Points are nonzero seven-bit vectors. A line consists of x, y and x XOR y for distinct points x,y. A plane contains seven such lines. The test is that no line appears twice. The group acts on row vectors, most significant bit first. The three generators, each written as the decimal values of its seven binary rows, are

    67  13 124 102   1   7   4
    64  99  85  72   4   2   1
    67  47  92  99  68  66   2

The [coordinate check](convention.py) verifies the group equality GJ = JGᵀ with invertible J whose rows are 8, 33, 10, 86, 15, 31, 39. Transposing all generators therefore gives a conjugate group. The result is independent of this convention.

An invariant family includes either every member of an orbit or none. Of 1,016 plane orbits, 269 contain an internal line collision. The survivors split into 718 of length 12 and 29 shorter ones. An orbit covers every line in each line orbit it meets, by transitivity. Therefore compatible choices use disjoint sets of line orbits.

The shorter orbits have 41,700 compatible subfamilies, including the empty one. Their maximum combined size is 33. Let a count full orbits and let s be the total number of planes from shorter orbits.

| a | What would be needed for 334 or more | Result |
|---|---|---|
| At most 25 | s ≥ 34 | Short families give at most 33 |
| 26 | s ≥ 22 | Every such family excludes 26 full orbits |
| 27 or more | A compatible subset of 27 full orbits | No such subset, even with no short orbits |

This exhausts the possibilities. The computation concerns invariant families of **at least** 334, so it does not depend on being able to delete one plane while preserving symmetry.

## The 26-orbit exclusion

Each full column uses seven of 214 line orbits of length 12. The input checker verifies a partition with 37 distinguished rows. Of those rows, each full column uses either three or zero. Every short family with s ≥ 22 occupies at least five. Thus the number x of three-row columns is at most 10.

* **x = 9 or 10.** Project the 20,176 qualifying short families onto the 37 rows. Projecting can only relax the constraints. Discard masks containing an already forbidden smaller mask, then use verified permutations preserving incidence. This leaves 54 representative masks. Enumerate disjoint choices of x three-row columns. Across the 54 masks there are 63,145,160 initial choices for nine and 476,854 for ten, including repeats. Search the remaining columns for a disjoint completion of size 26 − x. There is none.
* **x ≤ 8.** At least 18 columns then avoid the distinguished rows. The [partition and capacity argument](case26/ARGUMENT.md) shows how to choose an 18-column prefix. The search examined 737,024 representative prefixes. None could be extended by eight compatible columns.

The replay uses a second implementation. It reconstructs the constraints from the matrices and checks the reductions, rather than assuming optimizer success. [Geometry](case26/standalone.py) · [independent projections](case26/projections.py) · [search](case26/replay.cpp).

## The 27-orbit exclusion

Any 27 disjoint full columns leave 214 − 27 × 7 = 25 rows uncovered. Necessary modular identities restrict which sets of 25 are possible. A separate counting procedure verified all 84,713 class profiles. A recursive enumeration without symmetry reduction recovered 330,034 distinct candidate sets. The set comparison against the expansion of 41,879 representatives found no missing or extra sets. The exact-cover search on those representatives found zero completions. A second enumeration uses the same reduction, so a shared mathematical mistake remains a risk.

[Method and replay](case27/PORTABLE.md) · [short argument for 10,156 profiles](case27/MASKS.md) · [exact-cover checker](case27/cover.cpp).

## Reproduce

Use fresh copies, assertions enabled, Python 3.10+ and MSYS2 MinGW g++ on Windows. The case-26 search uses Windows resource counters and GCC bitset extensions. Run from this directory in PowerShell 7 with the compiler on PATH. The cases can run independently. Stop on any nonzero exit.

```powershell
python -I -B convention.py
if ($LASTEXITCODE) { throw 'Coordinate check failed' }
Set-Location case26
g++ -std=c++20 -O3 -march=native -Wall -static replay.cpp -o replay.exe
if ($LASTEXITCODE) { throw 'Compile failed' }
python -I -B run.py replay.exe
if ($LASTEXITCODE) { throw 'Case 26 incomplete' }
Set-Location ../case27
g++ -std=c++20 -O3 replay.cpp -o replay.exe
if ($LASTEXITCODE) { throw 'Compile failed' }
g++ -std=c++20 -O3 cover.cpp -o cover.exe
if ($LASTEXITCODE) { throw 'Compile failed' }
python -I -B run.py replay.exe cover.exe
if ($LASTEXITCODE) { throw 'Case 27 incomplete' }
```

The 26-orbit path checks 34 ranges. The 27-orbit path checks 79 enumeration units before the final cover test. On slower hardware individual resource guards may stop the computation. A missing, timed-out or interrupted range gives no exclusion. Both cases are software-dependent computer-assisted proofs. No proof assistant certifies their individual pruning decisions. See [sources and priority](../PRIORITY.md).
