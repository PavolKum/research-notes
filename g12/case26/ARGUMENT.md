# Reduction for 26 full orbits

The program partitions the 214 long line orbits into classes 0 through 23. The setup checks each column against these patterns. Exponents are multiplicities. Lowercase letters count the corresponding column types.

| Type | Columns | Classes of its seven rows |
|---|---:|---|
| A | 120 | 0, 1, 2, 3², 7² |
| B | 120 | 1², 2, 4², 8² |
| C | 32 | 2³, 5³, 6 |
| D | 72 | 3³, 4³, 6 |
| E | 248 | 3, 4, 5, 7², 8² |
| F | 126 | Four in one class among 3, 4, 5, 7, 8. Three in one of the ranges 9–12, 13–18, 19–23. |

Write `x = a + b + c` for the total number of A, B and C columns. The union of classes 0, 1, 2 consists of 37 rows. Only A, B, C touch it. Each uses three of these rows, and every qualifying short family needs at least five. Thus **3x + 5 ≤ 37**, so **x ≤ 10**. Projecting the 6,696 short masks to the 37 rows gives 1,848 distinct projections. Inclusion reduces this to 264, and the normalizer reduces them to **54** (42 of size five and 12 of size six). This covers every short family.

### When x is 9 or 10

For each projected mask, branch on a remaining distinguished row. Include each eligible column through that row in turn, removing conflicts on all seven rows, or leave the row uncovered if there is sufficient slack. Each choice uses exactly three distinguished rows. Once x columns have been selected, try all compatible completions with D, E and F. Dropping every other restriction from the shorter orbits can only enlarge the search.

### When x is at most 8

This branch can drop all short restrictions simultaneously. Any solution must have at least **18 D, E, F columns**. Generate the F part first. Its three groups of 8, 54 and 64 columns have 9, 1,935 and 3,497 disjoint subsets internally (including empty). Each has size at most 1, 4 and 4 respectively by its three rows in its range. Take their Cartesian product, checking all cross-group conflicts. This gives 14,882,967 F sets, 1,860,850 up to the normalizer.

For a fixed F set of size f, let `r_i` be the number of its rows in class i. Test all nonnegative integer counts with x ≤ 8 and a + b + c + d + e + f = 26 against the following row capacities, read directly from the patterns.

```
a ≤ 5                a + 2b ≤ 16          a + b + 3c ≤ 16
2a + 3d + e + r_3 ≤ 32                    2b + 3d + e + r_4 ≤ 32
3c + e + r_5 ≤ 16    c + d ≤ 5
2a + 2e + r_7 ≤ 32                        2b + 2e + r_8 ≤ 32
```

If no counts pass, discard the F set. Otherwise keep the inclusive range of feasible d, allowing gaps. Since d ≤ 5 and f ≤ 9, choose an 18-subset that retains **all** D and F, filling the balance with E. Such a subset always exists in a candidate solution. Enumerate these 18-subsets by disjointness. At each leaf try to add eight further columns among A, B, C and the remaining E. For only 696 of the 737,024 prefixes were even eight candidates individually compatible. None had eight mutually compatible extensions.



### Residual search

In the compatibility graph two columns are adjacent when they have no row in common. A mutually conflicting class contributes at most one element of a compatible set. If k columns are needed, grouping candidates into k−1 such classes forces a choice from outside those classes. Branch on every outside choice, retaining only compatible candidates and excluding earlier choices. A negative result covers all branches. A time limit is inconclusive.
