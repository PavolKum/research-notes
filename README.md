![Research notes. Four studies with checks you can run.](figures/cover.png)

**Reading with an AI agent?** Start with the [agent README](README-AGENTS.md). It maps each claim to the evidence, commands and failure conditions.

[Complete archive of the first three studies](https://github.com/PavolKum/research-notes/releases/tag/v1.0.0) · [What was checked](VERIFICATION.md) · [Prior work](PRIORITY.md)

---

## Smooth Sums · Distinct 5-smooth integers with bounded ratios

[![The last exception is 85,211. Nine exceptions above 50,000, then none after 85,211.](figures/smooth-sums.png)](smooth-sums/README.md)

Build a number by adding different integers made from the prime factors 2, 3 and 5. The largest term can be at most a third bigger than the smallest. How far do you have to go before every number works?

**85,211 fails. 85,212 works** with just 41,472 + 43,740. Every larger integer has a sum of its own. Lean checks the entire list of 1,547 exceptions and the proof that it ends there.

Tighten the ratio from **4/3 to 5/4** and the last gap moves to **4,820,631**. Lean 4 proves the complete list of 72,206 exceptions at 5/4 too. This fixed-ratio problem is related to Erdős problem 123.

The [Smooth Sums project](https://github.com/PavolKum/smooth-sums) includes an interactive graph and proofs through **7/6**. For 11,880,262,287 it gives the exact smallest ratio that permits a sum. The stronger claim that every larger integer works at 7/6 still requires two finite coverage assumptions.

[4/3 preprint](https://doi.org/10.5281/zenodo.25615086) · [4/3 proof](smooth-sums/PROOF.md) · [Prior work](smooth-sums/PRIORITY.md) · [All Lean proofs and graph · ZIP](https://github.com/PavolKum/research-notes/releases/download/v1.2.0/smooth-sums-v1.0.0.zip) · [Claim index](https://github.com/PavolKum/smooth-sums/blob/v1.0.0/results.json)

---

## Binary plane packings · 334 planes and order-12 symmetry

[![Finite geometry. For 334 planes the symmetry ceiling drops from 12 to 9, subject to the computational exclusions.](figures/symmetry.png)](g12/README.md)

Imagine fitting seven-point pieces together so no two share more than one point. A construction with **333 pieces** exists. Can one more fit? In the language of subspace codes, this is the A_2(7,4;3) problem.

We ruled out one way to do it. Under the last candidate symmetry group of order 12, every allowed arrangement stops at 333 or fewer. Combined with the published classification, a larger packing could have **at most nine symmetries**. Whether 334 is possible remains open here.

[Read the argument](g12/README.md) · [See the short counting proof](g12/case27/MASKS.md)

---

## Comparison selection · The sixth smallest of 17 distinct keys

[![Comparison selection. The sixth smallest of 17 has five smaller and eleven larger keys. The worst-case optimum is 29 comparisons.](figures/selection.png)](selection-17/README.md)

You have 17 balls of different weights and a balance that compares two at a time. Can you always find the sixth lightest in 28 comparisons? The minimum worst-case count is written V6(17).

**It takes 29 in the worst case.** A strategy for 29 was already published. The difficult part is ruling out every strategy that tries to save one comparison. Lean checks the strategy and the reduction to three smaller problems. Two separate programs check the remaining proof files.

[Follow the proof](selection-17/README.md) · [See why two keys matter](selection-17/lower/PROOF.md)

---

## Grain transport in a moving cup · Sliding versus detachment

[![Fluid dynamics. In one controlled test a grain rose 10.61 mm along a slope without losing contact.](figures/grain.png)](grain-transport/README.md)

Would a rib inside a cup lift sugar into the water, or would it just push grains up a slope?

In **72 of 96** controlled uphill paths, a grain rose more than 5 mm. It stayed in contact throughout all 96. A simulation that rewards height alone could choose the wrong cup. The experiments tell us what to measure next. They do not establish which design dissolves sugar faster.

[Explore the cup experiments](grain-transport/README.md) · [Inspect the test design](grain-transport/contact/PLAN.md)

---

**December 2026 · Open for independent review.** The studies include executable checks and state their assumptions. Historical priority remains unconfirmed.

Code and proofs were produced and checked by AI systems. Directed by Pavol Kumorovitz.

[MIT license for original code and documentation](LICENSE) · [CC BY 4.0 for original data and figures](NOTICE.md)
