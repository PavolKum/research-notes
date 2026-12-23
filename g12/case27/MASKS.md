# A short certificate for 10,156 profiles

Use the zero-based local row numbers of `data/union27.rows`. Define four masks, with inclusive ranges.

| Mask | Rows | Required number of omissions |
|---|---|---|
| A | 0–27 | 1 modulo 3 |
| B | 209–213 | odd |
| C | 0–7, 10–13, 18–21 | even |
| D | 4–15, 22–25 | even |

Every full column has intersection size zero modulo the indicated modulus with each mask, so omitted counts inherit the residues of the mask sizes. All four masks lie in classes 0, 1 and 2. Suppose exactly four omissions lie in those classes, exactly one of them in class 2. Since A and B are disjoint and B needs an omission, A contains just one. The two even masks force that one into A outside C and D, hence into rows 16, 17, 26 or 27, all in class 0. No class-2 row lies in B. The remaining two omissions must be in B since all class-0 and class-1 rows lie in A or B. Two is even, a contradiction.

[The check](cuts.py) tests all four congruences on 718 columns, verifies the class containments and counts 10,156 profiles with this obstruction. It also independently derives separating forms and tests all 8,960 and 9,600 prefix choices. The full replay needs no exception for these two profiles.
