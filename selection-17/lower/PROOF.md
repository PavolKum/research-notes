# From the three exclusions to sixth of seventeen

All ranks count upward from one. The keys are distinct. A deterministic adaptive comparison algorithm must be right on every total order. Write $V_k(n)$ for its minimum possible worst-case number of comparisons.

## Arithmetic

The checked inputs are $V_5(14)\ge23$, $V_4(15)\ge23$ and $V_6(15)\ge26$. Transfer gives $V_5(15)\ge24$ and $V_6(16)\ge27$. Apply the three-term inequality proved below twice.

$$
\begin{aligned}
 V_5(16)&\ge\min\{2+24,3+23,3+23\}=26,\\
 V_6(17)&\ge\min\{2+27,3+26,3+26\}=29.
\end{aligned}
$$

The argument uses no other numerical premise. It gives a lower bound for rank 6. The median of 17 has rank 9.

## Why the transfers work

For $1\le k<n$, the first comparison can be made free by replacing one of its keys with a fictitious maximum. Simulate all its later comparisons at zero cost. The remaining real problem has rank k among n-1 arbitrary keys. This proves $V_k(n)\ge 1+V_k(n-1)$.

For $n\ge5$ and $2\le k\le n-2$, use the three terms in Schönhage’s inequality from Knuth, volume 3, §5.3.3, exercise 26(b).

$$
 V_k(n)\ge\min\{2+V_k(n-1),\quad 3+V_{k-1}(n-1),\quad 3+V_k(n-2)\}.
$$

Here is a direct proof. Take any tree of depth B and contract comparisons whose answers are already known. Trace a path starting with n isolated labels. Give answers to maintain the following disjoint components for as long as possible. Each displayed edge points from smaller to larger.

| Component | Comparisons so far | Cost |
|---|---|---:|
| Singleton | none | 0 |
| Pair | `a<b` | 1 |
| Fork | `a<b, a<c` | 2 |
| Four keys | `a<b, a<c, c<d` | 3 |

Two singletons become a pair. When a pair's lower endpoint meets a singleton, make that endpoint smaller to form a fork. Two lower endpoints of pairs meet to form the four-key component, naming the smaller lower endpoint a. There can be no leaf during this process. There are at least two components, so no key's rank is fixed. In general a key with p known predecessors and q known successors can have positions p+1 and n-q in two linear extensions. Both follow by placing its predecessors first or its successors last, respectively.

Fix the first comparison outside the three continuation rules. It exists since every continuation reduces the component count. Use the first applicable row.

| Endpoint touched | Fix as fictitious keys | What remains of that component | Comparisons saved including this one |
|---|---|---|---:|
| Top of pair, leaf of fork, or d of four | that endpoint as maximum | singleton, pair, or fork | 2 |
| Root of fork or a of four | that endpoint as minimum | two singletons, or a singleton and a pair | 3 |
| b of four | b and d as the two greatest | pair `a<c` | 3 |
| c of four | c and d as the two greatest with `c<d` | pair `a<b` | 3 |

This covers every remaining endpoint type. If the tested comparison touches two fictitious keys choose any mutually consistent order of those keys. Its answer need only lead to a child of the given tree. Earlier answers have already been fixed.

**Why the saving applies on every real input.** Build all surviving components from disjoint groups of arbitrary real keys at the costs in the first table. A pair takes one test. Find the minimum of three in two tests to realize a fork, assigning the remaining labels arbitrarily. Any surplus information can be ignored. For a four-key component compare two pairs, then compare their minima, assigning a,b to the pair with the smaller minimum. These operations determine a mapping to the fixed prefix labels that realizes every earlier answer. Feed those answers to the original tree and then supply the free answer to the exceptional comparison. All further comparisons involving fictitious keys are also free. Label assignments depend only on comparisons already performed. The rank on the real keys is unchanged except for removing a fictitious minimum, which lowers the rank by one.

Thus a tree of depth B yields an ordinary tree within the appropriate residual budget in at least one row. Taking the minimum proves the inequality.
