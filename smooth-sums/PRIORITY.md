# Historical priority review

**Scope as of 24 December 2026.** The claim under review is an exact classification at the closed ratio 4/3 for sums of distinct positive 5-smooth integers. A proof that only finitely many exceptions exist, the exact last exception, a complete count, and a machine-checked classification are four different claims.

## Closest prior results

- [Paul Erdős, *Some of my favourite problems in various branches of combinatorics*](https://lematematiche.dmi.unict.it/index.php/lematematiche/article/view/587), problem 21, p. 239. The journal lists volume 47 (1992) and a 1993 publication date. Factor two and the eventual small-spread problem are historical questions.
- [Erdős and Lewin, *d-Complete Sequences of Integers*](https://brand.site.co.il/riddles/201507a_files/2153618.pdf), 1996, pp. 838 and 840. The two-base discussion concerns powers of 2 and 3. The last page considers eventual representations with three bases. No exact 4/3 threshold is given there.
- [Van Doorn and Everts, *Smooth sums with small spacings*](https://arxiv.org/abs/2511.04585), November 2025, p. 1. Their principal result is about **3-smooth** summands. They mention the factor-two question for 5-smooth summands.
- [Hou, Shakov, Kudeba and Principia Harness, Theorem 1.2](https://github.com/antoshashakov/Principia-Math-Solutions/tree/933af0bf8acc32e5be785319e9864e6dc5b24cea/erdos123). The July 2026 work includes a [22 July corollary for 2, 3 and 5](https://github.com/antoshashakov/Principia-Math-Solutions/commit/916092bbb4d59e96cd9c1c2a2d51d5f48d93fe77). Setting the ratio to 4/3 already implies **finitely many** failures, even with a strict inequality. The [formal statement](https://github.com/antoshashakov/Principia-Math-Solutions/blob/933af0bf8acc32e5be785319e9864e6dc5b24cea/erdos123/Challenge.lean) quantifies existentially over a threshold. It does not supply 85,212. The earlier explicit-threshold work mentioned in [verification notes §8](https://github.com/antoshashakov/Principia-Math-Solutions/blob/933af0bf8acc32e5be785319e9864e6dc5b24cea/erdos123/VERIFICATION.md) is a remaining lead. That text says the explicit material was excluded. The public theorem was inspected, without rebuilding that separate project.
- [Dominik M. B., *The sharp ratio for sums of distinct 5-smooth integers*](https://doi.org/10.5281/zenodo.25162011), 13 December 2026, Theorem 1 and Lemmas 2–3. This preprint already proves the optimal universal ratio 16/9 and the unique worst case 137. Its induction uses doubling and odd terms. That method deserves explicit credit. The paper does not state the 4/3 list. The local PDF was matched against the digest supplied by Zenodo.

## Does changing one parameter already prove the result?

No. In the 16/9 paper the starting window at 1,024 supplies all sums from 6,300 to 18,300. Restrict its terms to the closed 4/3 window at 1,024 and only ten remain. Even their total is just 11,972. The required starting interval is impossible there. The present proof uses a different starting set, two special two-term transitions and an explicit finite classification. This comparison alone establishes no novelty.

## Search coverage and limits

The review looked for the two numbers together and separately, for several segments of the exception sequence, and for descriptions using smooth numbers, narrow sums, multiplicative semigroups and the Erdős problem references. The searches included Zenodo records and author lists, OpenAlex, DataCite, arXiv, OEIS, GitHub and mathematics forums. Public author and version records were checked because ordinary web search missed a known relevant preprint. The two independent reviews used overlapping indexes. Their agreement cannot prove completeness.

The strongest finding is about the difference between the claims. The July theorem does not give a last exception, and the December theorem gives the sharp universal ratio. Neither statement settles the exact 4/3 list. No earlier public source giving the count and cutoff was located in the material checked. Search limits include partial indexing, intermittent rate limits, older material unavailable in full text, and the separate manuscript mentioned above. The distinction between ≤ and < matters even at 7.

No claim of first discovery or first formalization is made.
