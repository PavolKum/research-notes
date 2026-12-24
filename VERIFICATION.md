# Verification record

Local runs on 23–24 December 2026. All numbers are for these artifacts. Times are examples on a single Windows workstation. Assertions must remain enabled in the discrete-geometry checks.

## Sums of distinct 5-smooth integers

Lean 4.24.0 checked [E43.result](smooth-sums/Result.lean), the exact positive-integer classification, distinctness and length of the list, and its maximum. The cutoff is sharp. The standard axioms are propext, Classical.choice and Quot.sound. Clean Windows and offline Debian builds both rejected all six negative controls. [Replay instructions](smooth-sums/VERIFY.md) include a manual build order.

## Selection

The Lean 4.24.0 rebuild generated all five graph modules from the supplied data and checked their source bytes before compilation. It reported 64 theorem dependency checks. The final theorem has three explicit parameters. The strategy alone has no smaller numerical premises. A separate Python checker verified the 2,442 nodes and exercised 4,882 arcs.

The .NET generator reproduced each of the three exclusion files byte for byte. The C# and C++ readers returned the same node and citation counts on the files below. Each rejected the 16 negative controls. The readers were written for the same proof grammar, so the comparison checks implementations of the rules, not the validity of the rules themselves. See the [mathematical justification](selection-17/lower/METHOD.md).

| File | Comparisons excluded | Node visits | Cached states | Citations |
|---|---:|---:|---:|---:|
| five.gz | 22 | 1,630,300 | 334,787 | 1,109,933 |
| four.gz | 22 | 754,288 | 136,710 | 536,701 |
| six.gz | 25 | 99,911,534 | 18,263,311 | 70,368,191 |

The largest .NET verifier replay took about 30 seconds. Generating it took about 84 seconds. The portable check does not require the generator. Platform-specific time limits can cause incomplete runs on slower machines.

## Symmetry

* **Generators.** The three order-12 generators were compared row by row with Appendix B in the 2019 paper. A separate invertible map verifies equivalence under transposition.
* **Case 26.** All 34 ranges replayed from source in a fresh directory. Every deterministic counter matched, including 63,622,014 leaves for the high cases, 737,024 prefixes for the low cases, and 3,040,119,056 search nodes. Total solver time was about 19.4 minutes on one core. The two enumerations share some mathematical reductions.
* **Case 27.** A separate implementation regenerated 330,034 distinct omission sets over 84,713 profiles in about 6.7 minutes of single-core join time. Expanding all 41,879 representatives yielded the same sets, with zero missing, extra or duplicate sets. The separate exact-cover checker visited 7,622,229 nodes with no cover. It also checked positive and negative controls. The profile construction and reductions require human inspection in addition to rerunning the code.

## Grain transport

The [CPU replay](grain-transport/replay.py) reproduced 1,228 original, 978 damped and 222 reconstructed wrong decisions out of 3,360 per method. Of 96 reference uphill paths, 72 rose more than 5 mm and none detached. The largest rise was 10.6103 mm. All 96 positive pressure controls detached. A deliberately incomplete matrix was rejected.

The [archive audit](grain-transport/observations/check.py) recounts reduced observations only. It does not rerun the GPU simulation or substantiate real-world dissolution.

These are internal reproductions. None of the notes has been independently refereed outside this project. The claimed symmetry restriction depends on the correctness of the enumeration and, for the order-nine corollary, the published classification.
