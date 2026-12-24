![Research notes. Three studies with checks you can run.](figures/cover.png)

**Reading with an AI agent?** Start with the [agent README](README-AGENTS.md). It maps each claim to the evidence, commands and failure conditions.

[Complete verification package](https://github.com/PavolKum/research-notes/releases/tag/v1.0.0) · [What was checked](VERIFICATION.md) · [Prior work](PRIORITY.md)

---

[![Finite geometry. For 334 planes the symmetry ceiling drops from 12 to 9, subject to the computational exclusions.](figures/symmetry.png)](g12/README.md)

Imagine fitting seven-point pieces together so no two share more than one point. A construction with **333 pieces** exists. Can one more fit?

We ruled out one way to do it. Under the last candidate symmetry group of order 12, every allowed arrangement stops at 333 or fewer. Combined with the published classification, a larger packing could have **at most nine symmetries**. Whether 334 is possible remains open here.

[Read the argument](g12/README.md) · [See the short counting proof](g12/case27/MASKS.md)

---

[![Comparison selection. The sixth smallest of 17 has five smaller and eleven larger keys. The worst-case optimum is 29 comparisons.](figures/selection.png)](selection-17/README.md)

You have 17 balls of different weights and a balance that compares two at a time. Can you always find the sixth lightest in 28 comparisons?

**It takes 29 in the worst case.** A strategy for 29 was already published. The difficult part is ruling out every strategy that tries to save one comparison. Lean checks the strategy and the reduction to three smaller problems. Two separate programs check the remaining proof files.

[Follow the proof](selection-17/README.md) · [See why two keys matter](selection-17/lower/PROOF.md)

---

[![Fluid dynamics. In one controlled test a grain rose 10.61 mm along a slope without losing contact.](figures/grain.png)](grain-transport/README.md)

Would a rib inside a cup lift sugar into the water, or would it just push grains up a slope?

In **72 of 96** controlled uphill paths, a grain rose more than 5 mm. It stayed in contact throughout all 96. A simulation that rewards height alone could choose the wrong cup. The experiments tell us what to measure next. They do not establish which design dissolves sugar faster.

[Explore the cup experiments](grain-transport/README.md) · [Inspect the test design](grain-transport/contact/PLAN.md)

---

**December 2026 · Open for independent review.** These studies share inputs across implementations. Historical priority remains unconfirmed.

Code and proofs were produced and checked by AI systems. Directed by Pavol Kumorovitz.

[MIT license for original code and documentation](LICENSE) · [CC BY 4.0 for original data and figures](NOTICE.md)
