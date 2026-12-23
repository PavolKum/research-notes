# Replaying the bare 27-full test

Use Python 3.10+ and a C++20 compiler with assertions enabled. Use a fresh directory containing only the six source files named below. Point `D` at the directory containing the inputs. No solver, network, GPU, third-party library or machine-specific intrinsics are required. The source has been exercised on Windows with Python 3.14.3 and MSYS2 GCC 15.2.0. Other systems are unverified.

Required files under `D` are `inputs/v5.json`, `inputs/groups.json`, `union27.rows`, `core.txt`, `u27.data`, `lift4.txt`, `p2.jobs`, `walk1.txt`, `complete.bin`, `complete.sets`, `testsets.txt` and `deep.sets`. The two saved result files enter only at comparison and exact cover. All searches use the empty mask. Standard builds of `replay.cpp` read just `core.txt` and `p2.jobs`.

PowerShell 7 from a fresh copy, adjusting the path as needed. Run each line separately and stop on any error.

```powershell
$D = 'data'
python -I -B instance.py $D
python -I -B cuts.py $D
g++ -std=c++20 -O3 replay.cpp -o replay.exe
g++ -std=c++20 -O3 cover.cpp -o cover.exe
python -I -B batch.py replay.exe $D 0
python -I -B batch.py replay.exe $D 1
```

Repeat the last line for batches 2 through 15 in order. Then run

```powershell
python -I -B compare.py $D
.\cover.exe $D
```

Batch 0 handles four ordinary intervals including both direct cuts. Batches 1 through 15 each handle five consecutive pieces of profile 70696. For a slower machine run units separately using `replay.exe D first end output.set slice slices` and redirect standard output to the matching `.log` named by `units()` in `batch.py`. The batch wrapper has a 98-second deadline. Each C++ process also has its own wall-clock guard. A partial batch or timeout gives no conclusion. The batch wrapper refuses to overwrite a log. Existing saved logs can instead be inspected with `compare.py`, which checks coverage and equality of the outputs without redoing the joins. Exact cover can run in separate adjacent half-open intervals using `cover.exe D first end`.

## Why the checks work

1. **Incidence.** `instance.py` reproduces the order-12 action from two local generator lists, enumerates binary spans and checks the Gaussian counts of lines and planes. Within a plane orbit of size w, if a representative has n lines in a line orbit L, every line in L appears nw/|L| times by transitivity. Discard internal collisions. Compare the resulting 718 full columns, each on seven distinct long rows, against the entire supplied file. Exhaust short choices independently. Check the 321 example by direct pair disjointness and orbit closure.
2. **Profiles.** Every label sum is zero on each full column, including eight class coordinates modulo 101 and eight more modulo 3. The 25 omitted rows must sum to the all-row vector. Validate every stored profile and independently count them. For the last 15 classes, impose the equations supported only there. For each remaining suffix, look up all matching first-five counts while enumerating the four middle counts. Equality of cardinalities and distinctness proves the sorted job list is complete.
3. **Partitions.** `replay.cpp` sorts each class by its binary label. When a single list exceeds two million choices, divide the 32 rows into 15 and 17 and take every possible division of the chosen count. Flat lists are colexicographic. At size r, combinations with largest index j occupy the interval [C(j,r),C(j+1,r)). This also partitions the 35,960 class-7 choices of profile 70696 directly, with no symmetry. The mixed radix of two child lists is the first index plus the first width times the second index. The planner uses floating-point estimates only to select the join tree and whether to try extra necessary tests. It checks integer widths independently.
4. **Pruning.** For a piece, subtract a fixed choice for each outside block from the target. All actual outside choices differ by sums of within-block row differences. Map the labels by a homomorphism killing those differences. Every genuine solution must match the projected residual. This same test applies to a whole profile, to small pieces screened directly, and to each internal join. At a join, enumerate both children, retain every matching hash pair, and verify exact original labels at the root. Collisions can only increase work. Tables that fill are handled by replaying deterministic lists in consecutive pages. Size and time failures terminate without a completion record.
5. **Map.** For the 2-primary part, normalize each odd mod-4 pivot and eliminate its coordinate by subtracting a multiple of that pivot. Clearing low bits first and then the high bits implements the same subtraction, since twice the pivot changes only high bits. Eliminate binary pivots among remaining order-two rows. For a remaining pure high-bit generator 2h, choose a coordinate i with h_i=1. Subtract the old coordinate i from every other coordinate in its support and replace i by twice its old value. This additive map kills 2h. Process high pivots in increasing order so later generators have zeros at earlier pivots. Eliminate ternary coordinates separately by field operations. The source tests the images of the generators it uses for exclusions.
6. **Output.** `compare.py` requires all 79 completed intervals, checks the profile of every individual output and the class-7 rank in every special interval. It requires unique raw outputs and exact equality with the disjoint expansion of the saved text and binary representatives. `instance.py` verifies that the eight actions form a group preserving the column family. Hence one exact-cover test per representative suffices.
7. **Cover.** `cover.cpp` stores only the occupied rows on each search path. It chooses an uncovered row and tries all columns through it that avoid the occupied rows, testing the seven-row masks directly. Any completion uses one of those columns. A row without any allowable column proves that branch impossible. It accepts known real complements and a 27-column control formed by adding two synthetic columns to a known 25-column cover. The same artificial target fails when all columns through one required row are removed.

The remaining trust is in the mathematical identification of the supplied generators, the checker sources and their execution. There is no independently certified proof trace for each individual join or recursive exact-cover rejection.
