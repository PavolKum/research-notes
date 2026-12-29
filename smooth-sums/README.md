# Sums of distinct 5-smooth integers at ratio 4/3

In Smooth Sums, you add one or more distinct 5-smooth numbers, meaning 1 or any product of 2s, 3s and 5s. Choose a ratio r > 1 and require the largest term to be at most r times the smallest. Is there a last positive integer you can’t make, and if so, how fast does it grow as r approaches 1 from above?

[Published 4/3 preprint](https://doi.org/10.5281/zenodo.25615086) · [Smooth Sums proof collection](https://github.com/PavolKum/smooth-sums/tree/v1.2.0) · [7/6 proof ZIP and checksum](https://github.com/PavolKum/research-notes/releases/tag/v1.3.0)

**Every integer from 85,212 onward is a sum of distinct 5-smooth integers whose largest term is at most four thirds of the smallest.** Exactly **1,547** positive integers fail this condition. The last is **85,211**.

The very next integer works with two terms.

> **85,212 = 41,472 + 43,740**
>
> 41,472 = 2⁹ × 3⁴ and 43,740 = 2² × 3⁷ × 5. The larger term is about 5.5% bigger.

[Paper (PDF)](four-thirds.pdf) · [LaTeX source](four-thirds.tex) · [Read the proof](PROOF.md) · [See the 1,547 exceptions](exceptions.txt) · [Check the Lean theorem](Result.lean) · [Review prior work](PRIORITY.md)

## Beyond 4/3

At 6/5, allowing equality gives a last gap of 261,669,009. Forbidding equality moves it to 456,252,876. [Both theorems and their replay package](https://github.com/PavolKum/smooth-sums/releases/tag/v1.2.0) are in the dedicated project.

The [5/4 theorem](https://github.com/PavolKum/smooth-sums/blob/v1.1.0/five-four/lean/Final54.lean) classifies all 72,206 positive exceptions and proves the largest is 4,820,631. The [7/6 theorem](https://github.com/PavolKum/smooth-sums/blob/v1.1.0/seven-six/ReplayResult.lean) proves 11,880,262,287 is the last gap under both conventions. Every larger total works. The full exception count at 7/6 is outside this proof.

The [verification guide](https://github.com/PavolKum/smooth-sums/blob/v1.1.0/seven-six/README.md) explains how the proof covers all larger totals and proves the exact interval of equivalent rational bounds. The 4/3 paper and the local replay below remain specific to 4/3.

## The rules

A 5-smooth integer has the form 2ⁱ3ʲ5ᵏ, where i, j and k are nonnegative integers. The number 1 is allowed. A single term is allowed. Repeated terms are forbidden. The inequality includes equality. For example, 7 works because 7 = 3 + 4.

| Question | Lean result |
|---|---|
| Exactly which integers work? | [E43.classification](Result.lean) proves both directions for every positive integer. |
| Is the list free of duplicates? | [E43.count](Lower.lean) checks distinctness, length and the largest entry. |
| Is the boundary sharp? | [E43.cutoff](Result.lean) proves that 85,211 fails and everything larger works. |

## Why an infinite problem has a finite check

A finite set of 33 numbers supplies an unbroken run of more than 30 million subset sums. Double each term and all these sums become even. Adding selected odd terms fills the missing odd totals and extends the run. Lean checks that the new run meets the old one and that the process can continue forever. A separate finite calculation handles every smaller number.

## Try it

In the extracted directory, using Python 3.10 or later, run

```
python -B example.py 7 85211 85212 1000000000001
```

The example finder checks its own answers. It is separate from the proof. To verify the theorem with Lean 4.24.0 on PATH, run

```
python -B replay.py
```

[Verification guide](VERIFY.md)

## Attribution

The doubling argument builds on [Dominik M. B.](https://doi.org/10.5281/zenodo.25162011). [Hou et al.](https://github.com/antoshashakov/Principia-Math-Solutions/tree/933af0bf8acc32e5be785319e9864e6dc5b24cea/erdos123) had already established eventual existence. The exact cutoff and the full exception list are the focus of this note. Historical priority remains unconfirmed.

Code and proofs were produced and checked by AI systems. Directed by Pavol Kumorovitz.
