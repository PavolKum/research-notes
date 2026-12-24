# How to verify the result

**Start with [Statement.lean](Statement.lean) and [Result.lean](Result.lean).** The theorem concerns positive integers, distinct summands with nonnegative exponents, and a closed ratio. A bound on the number of summands is not part of the problem.

## Clean replay

Install Lean 4.24.0 and Python 3.10 or later. No Mathlib, external solver or additional Python package is required. With Lean on PATH, run the following in the extracted folder in PowerShell 7 or a POSIX shell.

```
python -B replay.py
python -B example.py --test
```

If Lean is elsewhere, pass its executable path as the first argument of replay.py. The replay makes a new temporary directory, copies only the Lean sources, resets the module path for the build and compiles one module at a time. It checks the correspondence between the list in [Shared.lean](Shared.lean) and [exceptions.txt](exceptions.txt), and requires the axiom reports and six negative controls.

For a manual check, start in a clean folder containing only these eight Lean source files. Set LEAN_PATH to that folder. Compile each with `lean -j 1 -M 840 -o Name.olean Name.lean` in this order.

1. Shared
2. Statement
3. Ray
4. Tail
5. Start
6. Lower
7. Upper
8. Result

The replay output includes the version, hashes of the checked sources, statements and axiom lists. Lean's kernel checks both the finite witnesses and the infinite step. The proof uses the standard axioms propext, Classical.choice and Quot.sound. It does not import the earlier 3/2 result. The Python example finder and any separate search program are unnecessary for the theorem.

## What could fail?

| Check | Error it can detect |
|---|---|
| Membership and cardinality tests | Omitting 85,211, inserting 85,212, or reporting 1,546 exceptions |
| Smoothness test | Incorrectly treating 85,211 itself as smooth |
| Subset-sum tests | Using 3 twice in the list [3,4], or dropping 43,740 from the two-term witness for 85,212 |
| Exact list comparison | A difference between the downloadable text list and the theorem |
| Separate Python examples | Mistakes when constructing sums for small integers, the endpoints of the starting band and very large integers |

## How to read the finite checks

The proof of impossibility needs a complete list of eligible summands. Lower proves closure of a 301-element pool through 85,211. The proof of possibility only needs a sufficient set of witnesses. Upper certifies 196 lists in nine ranges. For the infinite argument Start checks one 33-element list and five explicit transitions before invoking Tail. All of these data are included as Lean terms. The generation procedures are outside the mathematical trust boundary.

The result is a statement about integers. Lean cannot check whether a different source established it earlier.

## Reproduction record

On 24 December 2026 the same eight source files passed clean Lean 4.24.0 builds on Windows 11 with Python 3.14 and in a network-disabled Debian 12 container with Python 3.11.2. Both runs rejected the six false statements and passed the separate example tests. The observed replay times were about 97 and 50 seconds respectively, excluding tool installation. These times depend on the machine and other workloads.

The paper was typeset with Tectonic 0.17.0. Its source is [four-thirds.tex](four-thirds.tex). Rebuilding the paper is optional and separate from the proof.
