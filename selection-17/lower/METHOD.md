# Why the bounded exclusions work

## Problem

The state is a strict partial order P on the remaining labels, the one-based required rank k and an integer budget r of further binary key comparisons. The input ranges over all linear extensions of P. A leaf must identify the selected label. A feasible strategy is deterministic and adaptive and must satisfy the budget on **every** order.

## Exact rules

1. A key with at least k predecessors must be high, and one with more than n-k successors must be low. Delete them, subtract the number of low keys from k, and keep the induced order. The deleted low keys form a down-set, the high keys an up-set. Every order of the survivors extends by putting these two groups first and last, respectively, in fixed internal orders. This proves that solving the smaller instance is necessary. It is also sufficient since the rank in the surviving order is exactly the adjusted rank. Each survivor can attain the desired rank. Place its strict predecessors first to minimize its position or its strict successors last to maximize it. Adjacent swaps of incomparable keys connect the resulting extensions and attain every intermediate rank. Adding x<y inserts all relations between the down-set of x and up-set of y, both taken inclusively. Only these sets can acquire new forced lows and highs, respectively.
2. With n candidates, fewer than n leaves cannot work. In a reduced minimum or maximum problem all keys are incomparable, so n-1 comparisons are necessary and sufficient. A single key is solved.
3. Otherwise try every incomparable pair, requiring both orientations to be feasible at r-1. Known comparisons cannot help. Incomparable keys have both orientations possible. Identical sets of predecessors and successors permit swapping labels, without changing other comparisons. Compare representatives of two different twin classes or two members of a single nonsingleton class. Duplicate tests in a class are harmless.
4. A cache entry describes a full labelled order up to a permutation, k and n. A different permutation can give a missed hit, never an invalid identification. Hashes choose buckets. All bits of the encoding must match. Cache bounds say infeasible below a threshold or feasible at or above a threshold. Replacement forgets information. A timeout is a separate outcome, never a proof.
5. The packed encoder orders the vertices first by predecessor count, which strictly increases along every edge. It stores all i predecessor bits at row i (zero-based), hence at most 105 bits for 15 keys. It then stores n and k. Search bounds sit above the payload.

## Leaf lower bound

For each order ideal L of size k-1, take only those input orders with L first. Let t be the number of minimal keys outside L in the induced complement H. The answer is the minimum of H. Any correct comparison tree needs at least 2^(t-1) leaves on these inputs. To see it, fix all keys of L internally and place the t minima of H next, in arbitrary order, followed by the remaining keys in a fixed compatible order. Only comparisons among the t keys can matter. Every path to a certified minimum must make at least t-1 informative comparisons, since one comparison rules out at most one current minimum. After constant branches are contracted the binary tree has minimum leaf depth t-1. Different ideals use disjoint leaves since a correct leaf fixes L. Therefore

    sum_{L ideal, |L|=k-1} 2^(t(L)-1) <= 2^r

is necessary. Apply it to the reversed order and reversed rank as well. The enumerator branches over the minimal keys that can be removed next and bars every earlier skipped choice in that branch. Each ideal has exactly one such enumeration, greedily removing the smallest available label in the ideal. The minimal set is updated after each removal. A partial sum can already refute a budget.


## Extra one-sided shortcuts

* If the stronger order P+(x<y) is infeasible at r-1, then P+(a<b) is also infeasible there for every a<=x and y<=b. The latter relation is implied by x<y. This can rule out the whole comparison a:b. Any skipped pair must have one such losing orientation. Comparing a promising pair first or testing the expected harder outcome first is only ordering.
* One may pin a disjoint set of minima first and maxima last, then solve on the survivors with the rank adjusted for the removed minima, provided it stays in range. This restricts the allowed inputs and can only make the task easier. Simulate all comparisons with pinned keys for free, using a fixed order within each pinned set. The generator first tries maximal candidates with k-1 predecessors or minimal candidates with n-k successors. If neither applies, at n>=10 and r>=8 it also tries one maximum with at least two lower covers, or one minimum with at least three upper covers. A lower cover is an immediate predecessor with no intervening vertex, and dually for an upper cover. These thresholds guide search only. The checker demands an actual proof of impossibility after pinning, or ordinary comparison coverage.

## Provenance

The basic decision recurrence, candidate reduction and compatible-solution count are described by [Dörrer et al., SEA 2025, sections 2–3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol338-sea2025/LIPIcs.SEA.2025.16/LIPIcs.SEA.2025.16.pdf).
