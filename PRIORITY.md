# Sources and priority

Literature checks dated 23–24 December 2026. A claim can be a consequence of earlier work even when its numerical value is absent from a table. These notes separate what a source states from what we derive.

## Sums of distinct 5-smooth integers

[The source review](smooth-sums/PRIORITY.md) distinguishes the exact 4/3 list from prior results. [Hou et al.](https://github.com/antoshashakov/Principia-Math-Solutions/tree/933af0bf8acc32e5be785319e9864e6dc5b24cea/erdos123) give eventual existence. [Dominik M. B.](https://doi.org/10.5281/zenodo.25162011) gives the universal 16/9 bound and an earlier doubling argument. No priority claim is made for this classification.

## Selection

| Date | What the source supplies |
|---|---|
| 1974 attribution | [Knuth's first-edition change file](https://www-cs-faculty.stanford.edu/~knuth/err3-1e.ps.gz), §5.3.3, exercise 26(b), attributes the three-term inequality to A. Schönhage. The entry for p. 220 is dated 19 December 1976. The exercise extends the bound to the single selected key. This is a historical attribution, not evidence that the particular value for 17 was published then. |
| 2025 | [Dörrer et al., SEA, Table 3, p. 16:12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol338-sea2025/LIPIcs.SEA.2025.16/LIPIcs.SEA.2025.16.pdf#page=12) supply the smaller exact comparison counts. Applying the older inequality gives a lower bound of 29 for rank six of 17. This last step is a deduction here. |
| 13 October 2026 | [Jonathan Cremer, Theorem 3 and Table 2](https://arxiv.org/pdf/2610.18740#page=2) gives 29 as an upper bound and lists 28–29. His paper also provides Lean verification of the upper bounds. See the [companion release](https://doi.org/10.5281/zenodo.23346948). |
| This note | A short direct argument, a checked strategy and three replayable lower-bound certificates. The claim that the two bounds coincide was already deducible from those sources by October 2026. We did not establish the first explicit statement. |

The proof uses two fixed extreme keys in one branch. It does not depend on resolving the wording of a particular edition of Knuth's answer. We do not claim a correction to the theorem, a new general inequality or a new upper bound.

Additional checks included [Oksanen's table](https://www.cs.hut.fi/~cessu/selection/), [OEIS A360495](https://oeis.org/A360495), [Tang and Sun](https://arxiv.org/abs/2612.27009), the terms “sixth of 17”, “6th smallest”, complementary rank 12, and notation variants of V₆(17). We located no earlier explicit equality in the material inspected. The complete historical literature, book editions, unpublished solutions, repository histories and inaccessible full texts have not been exhausted. In particular, we did not verify the printed second-edition answer or the full [Gasarch, Kelly and Pugh paper](https://doi.org/10.1145/235767.235772).

## Binary plane packings

* [Heinlein, Kiermaier, Kurz and Wassermann](https://doi.org/10.3934/amc.2019029), 2019, give a construction of size 333. Their [Theorem 1](https://arxiv.org/pdf/1708.06224#page=2) restricts the automorphism group of a packing of at least 334 to order at most 12. [Appendix A](https://arxiv.org/pdf/1708.06224#page=12) excludes order 10 and identifies a single remaining order-12 class. The three generators are in [Appendix B](https://arxiv.org/pdf/1708.06224#page=16).
* [Heinlein's dissertation](https://epub.uni-bayreuth.de/id/eprint/4049/1/Dissertation_Heinlein_final.pdf#page=174) describes the earlier group elimination. [Kurz's survey, Theorem 6.6 and following discussion](https://arxiv.org/pdf/2112.11766#page=103), still lists this candidate. We compared the matrix rows with [the earlier survey text](https://epub.uni-bayreuth.de/id/eprint/7398/1/chap_subspace_codes_arxiv.pdf#page=76).
* The present computation excludes size 334 or more for that class. The order-nine consequence uses the published classification. The computation does not re-prove the classification.

We checked indexed literature under G₁₂,₁, order-12 symmetry, the binary q-analog of the Fano plane, and A₂(7,4;3), including author repositories and tables. We did not locate an earlier exclusion in those checks. Results about mixed dimensions, only 381 planes, or local exchanges near one construction do not settle this question. An independent check of subsequent work and the generator convention is still warranted. Priority remains unconfirmed.

## Grain transport

This is a numerical case study. It makes no claim to a new fluid solver, a new drag law, a new cup design or a physically validated result. The host tests exercise a frozen local grain update against manufactured velocity fields. For background on the separate problem of representing solid boundaries on staggered grids, see [Quirós Rodríguez et al.](https://arxiv.org/abs/2211.10698) and [Luchini et al.](https://arxiv.org/abs/2506.14328). Neither paper validates this grain model.
