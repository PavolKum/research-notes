# Distinct 5-smooth sums at ratio 4/3

**Exactly 1,547 positive integers fail the test. The last is 85,211.** The next integer is 41,472 + 43,740, and every larger integer works as well.

[Preprint and original proof](https://doi.org/10.5281/zenodo.25615086) · [Statement of record](Challenge.lean) · [Solution](Solution.lean) · [Provenance](formalization.yaml)

The allowed terms are products of nonnegative powers of 2, 3 and 5, including 1. A sum must use each chosen term once. The largest term can be at most four thirds of the smallest. The inequality includes equality, so 7 = 3 + 4 is valid. A single term is valid.

## What to check

* **FourThirds.classification** states that a duplicate-free list of exactly 1,547 positive integers, with maximum 85,211, describes all failures. The equivalence covers every positive input. [Shared.lean](Shared.lean) contains the explicit witness E43.ex.
* **FourThirds.cutoff** states that every integer at least 85,212 works and that its predecessor fails. The statement spells out the powers, distinctness, sum and ratio using Lean's standard library.

The public Challenge contains two deliberate proof holes. The Solution has no such dependency. Both modules present the same two theorem types. In each, the pairwise comparison of all terms includes the largest against the smallest. Requiring all pairs is equivalent to that single extremal condition.

## Why this is a finite verification

[Lower](Lower.lean) proves impossibility by allowing every candidate minimum and exhausting the compatible terms. [Upper](Upper.lean) uses sufficient witness sets for the positive cases up to 21,321,295. Finite checks are kernel computations. No external computation or literature premise is assumed.

[Start](Start.lean) verifies a set of 33 terms covering every integer from 21,321,295 to 51,814,505 by subset sums. [Ray](Ray.lean) doubles the terms and adds selected odd terms, preserving distinctness and filling the gaps between even sums. Two early steps have just two selected odd terms. [Tail](Tail.lean) proves three suitable terms are available indefinitely. Adjacent covered intervals overlap. [Result](Result.lean) combines these arguments.

The problem concerns explicit thresholds in additive number theory. [Hou et al.](https://github.com/antoshashakov/Principia-Math-Solutions/tree/933af0bf8acc32e5be785319e9864e6dc5b24cea/erdos123) give eventual existence for arbitrarily small fixed positive spreads. [Dominik M. B.](https://doi.org/10.5281/zenodo.25162011) supplies the earlier doubling idea and sharp universal ratio 16/9. The 4/3 paper focuses on the exact exceptional set. This does not resolve a new claim of priority or address the strict inequality.

## Reproduction and attribution

Use Lean 4.37.1, then run `lake build Challenge Solution` and the Palomar verification workflow. The repository has no third-party Lean dependencies. The [original release](https://github.com/PavolKum/research-notes/tree/11feb5dd8dc3b8504352914b777c282fe84a30d0/smooth-sums) used Lean 4.24.0. The port introduces explicit module exports, unfolds the bit-interval predicate in two proofs and updates two Boolean lemma names.

Code and proofs were produced and checked by AI systems. Directed by Pavol Kumorovitz. See the metadata for the role of automation. No external human peer review is claimed.
