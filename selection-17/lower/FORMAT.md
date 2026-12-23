# How to replay the lower-bound certificates

Use PowerShell 7 from this folder. The installed .NET SDK 8.0.428 and runtime 8.0.34 supply the compiler and libraries. The driver compiles the checker from source, runs the small check and the three actual exclusions, then runs the negative controls. It does not invoke the generator, read any table or use any saved search memo.

```powershell
pwsh -NoProfile -File .\check.ps1
```

For just the largest file, the two commands in a single PowerShell session are

```powershell
& .\build.ps1 -Verify
dotnet verify.dll 15 6 25 25 six.gz
```

The arguments are n, rank, budget, log2 of the number of hash slots and the file. The fourth argument changes only storage. Timeouts, table exhaustion, malformed data or an unproved root fail verification. The supplied checker has a 90-second limit per file. The largest run needed about 28 seconds and 566 MB peak working set here.

## Optional regeneration

Run each command separately after building the generator. Use unused file names. The generator opens its output with CreateNew. Do not rely on partial output. The long run used about 68 seconds and no previous state.

```powershell
& .\build.ps1 -Prove
dotnet prove.dll 6 3 7 12 trial-small.gz
dotnet prove.dll 6 3 8 12 trial-positive.gz
dotnet prove.dll 15 4 22 22 trial-four.gz
dotnet prove.dll 14 5 22 22 trial-five.gz
dotnet prove.dll 15 6 25 25 trial-six.gz
```

The second run above is deliberately feasible. Its output cannot verify as an exclusion. The generator's search results are dispensable once the proofs are available.

## Certificate grammar

After gzip decompression the header is five bytes, ASCII `S1`, n, k and r. The checker requires the externally supplied target to match. One node follows, starting from the empty order on labels 0 through n-1. No trailing decompressed bytes are allowed. A node either proves impossibility at this budget or makes no claim. The root must prove impossibility. All states are reduced after each comparison or pin as explained in [METHOD.md](METHOD.md).

| Byte, decimal | Meaning |
|---:|---|
| 0 | No assertion. Carries no evidence for its parent. |
| 1 | Check more than 2^r possible answers, or a reduced minimum or maximum requiring n-1 > r. |
| 2 | Cite a completed exclusion of this same order and rank at a budget at least r. |
| 3, 4 | Check the weighted ideal inequality in the forward or reversed order. |
| 5 | Begin a list of children. |

Inside a child list, one byte packs the endpoints x,y in the high and low nibbles. It must describe two active, distinct, incomparable labels. The following node uses the closure after x<y and budget r-1. The other list bytes are

| Byte, decimal | Meaning |
|---:|---|
| 240 | Read two little-endian 16-bit masks, lows then highs. They must be disjoint sets of active minimal and maximal keys. Place them first and last, delete them and adjust k by the low count. A child follows at r, with a nonempty surviving problem and valid rank. |
| 254 | Close list without proving its parent. Internally checked descendants remain valid. |
| 255 | Close as proved. A successful extremal restriction or coverage of every possible next comparison is mandatory. |

For a comparison child carrying a proof, the checker covers all directed pairs (i,j) with i at or below x and j at or above y. Any algorithm that survived i<j would work on the more constrained child x<y. For each unordered pair one covered direction suffices. Exchanging labels with identical strict predecessor and successor sets preserves the problem. The checker requires coverage across all distinct classes and within each nonsingleton class. Search order is unrestricted. A list of abandoned children or an interrupted run cannot prove a node.

## Citation identity

The C# verifier has its own memo, initialized empty. It inserts only checked exclusions, never pending claims. It independently builds strict predecessor and successor rows and enumerates ideals by including a minimal key or excluding its remaining upper cone. The generator instead enumerates ideals by a sequence of available choices with a skip mask.

A label permutation is chosen by sorting each key v by the following tuple.

1. `s(v) = 16 * predecessor_count + successor_count`.
2. `(0xa843 * sum s(predecessors) + 0x1d75 * sum s(successors)) mod 65536`.
3. Current label.

The first component strictly increases along every edge. For the vertex in zero-based position i, store the complete i-bit predecessor mask at offset i(i-1)/2. This takes at most 105 bits. Bits 105 through 112 store 16n+k. The two words are compared exactly. The checker's open-addressed table resolves collisions and stores the largest proved budget for each encoding. Equal encodings give an isomorphism by matching positions. Different encodings for isomorphic orders can only lose reuse.

## Adverse checks and other evidence

[mutations.py](mutations.py) produces the deliberately invalid files in `tests/`. [controls.ps1](controls.ps1) checks nonzero exit and the rejection reason. For each larger file it presents 65,536 decompressed bytes with both the requested and encoded budget raised by one. The failure must occur inside the proof, before end-of-file. The controls demonstrate detection of those faults. They are separate from the proof.


The C++ reader stores the triangle by appending rows to a 128-bit key, with a separate size tag. It counts ideals by successively taking eligible minima while retaining skipped minima in the complement. This differs from the C# traversal.
