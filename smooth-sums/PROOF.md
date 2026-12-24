# Proof of the exact 4/3 classification

Write W(B) for the 5-smooth integers in the closed interval [B,4B/3]. Write S(B) for the subset sums of W(B), including zero. For positive m, membership in at least one S(B) is equivalent to the required representation. One direction uses B equal to the smallest summand. In the other direction the smallest term can only be larger than or equal to B.

The Lean definition [E43.Fits](Statement.lean) uses integer inequalities 3u ≤ 4v for all ordered pairs of terms. Taking u largest and v smallest gives exactly the desired condition.

## 1. The finite interval

Through 21,321,295, the positive cases and negative cases are proved separately.

For a finite list of distinct terms, start with the integer 1, whose only set bit is at position zero. For each v replace the bitset t by t OR (t shifted left v places). Each set bit either omits v or includes it once. [Shared.lean](Shared.lean) proves that this gives actual sums, and that every sum using distinct terms from the list has its bit set.

* [Upper.lean](Upper.lean) supplies a collection of lists for each of nine ranges. Each list has smooth distinct entries with the required spread. The union of the **sum bitsets**, together with the exceptional bits, covers each range. A valid sum uses just one list. The checker uses only the proposed lists, so how they were found is immaterial.
* [Lower.lean](Lower.lean) proves that its pool contains every smooth number through 85,211 by checking closure under multiplication by 2, 3 and 5 up to that limit. For each possible smallest term a, it considers every pool member v with a ≤ v and 3v ≤ 4a. The union of their subset-sum bitsets has no bit in common with the proposed exception list. No larger term could occur in a positive sum of this size.

## 2. A single starting interval

At B = 1,913,758, [Start.lean](Start.lean) supplies 33 distinct members of W(B). Their subset sums include **every integer from 21,321,295 through 51,814,505**. There are 30,493,211 such integers. Both the terms and the coverage are checked in Lean.

Suppose [x,y] is contained in S(B) and

    2x + 3B ≤ y.

Let a < b < c be odd members of W(2B). Each is at most 8B/3. Then [2x+a, 2y+b+c] is contained in S(2B). To see this, reduce a target m to an earlier sum by the following rule.

| Target | Remove before halving |
|---|---|
| Even and m ≤ 2y | Nothing |
| Even and m > 2y | b + c |
| Odd and m ≤ 2y + a | a |
| Odd and m > 2y + a | a + b + c |

The remainder is even and belongs to [2x,2y]. In particular b+c ≤ 16B/3 ≤ 2(y−x), so subtracting the pair cannot jump over the earlier interval. After halving, use the representation in W(B), double its terms and restore the chosen odd terms. The doubled terms are even and the added terms distinct, so there is no duplication.

The starts and ends of the intervals overlap since 2x+a ≤ y. The next interval has the same useful property, since

    (2y+b+c) − 2(2x+a) = 2(y−2x) + (b−a) + (c−a) ≥ 6B.

For a step with just two odd terms a < b, the guaranteed interval is [2x+a,2y+b]. For an even m above 2y, remove a+b. For an odd m above 2y+a, remove b. All other cases are unchanged. The next inequality has to be checked separately at a two-term step. See [Ray.lean](Ray.lean).

## 3. Five explicit steps

The following transitions are checked numerically in Lean using those two lemmas. Every interval overlaps the previous one.

| B | Left end | Right end | Odd terms used to reach this row |
|---:|---:|---:|---|
| 1,913,758 | 21,321,295 | 51,814,505 | Starting set |
| 3,827,516 | 46,743,215 | 112,840,654 | 4,100,625 · 4,428,675 · 4,782,969 |
| 7,655,032 | 101,458,045 | 235,446,933 | 7,971,615 · 9,765,625 |
| 15,310,064 | 220,494,215 | 489,878,241 | 17,578,125 · 18,984,375 |
| 30,620,128 | 472,629,055 | 1,050,833,982 | 31,640,625 · 34,171,875 · 36,905,625 |
| 61,240,256 | 1,006,767,485 | 2,239,842,624 | 61,509,375 · 66,430,125 · 71,744,535 |

## 4. Why it never stops

For rational t from 120,000,000 to 360,000,000, [Tail.lean](Tail.lean) gives explicit triples of odd smooth numbers between t and 4t/3. For any larger t, divide by three repeatedly until t is in this range, then multiply the chosen terms back by the same power of three. They remain distinct, odd and smooth.

The next doubled base is 122,480,512, so three odd terms are always available from here onward. Each right endpoint more than doubles, and the overlap and width inequalities persist. This proves coverage without an upper limit. [Result.lean](Result.lean) combines that fact with the finite interval and the exact list.

The argument uses the doubling idea in [Dominik M. B.](https://doi.org/10.5281/zenodo.25162011). The smaller ratio here requires its own starting set, finite classification and proof that the supply of odd terms suffices.
