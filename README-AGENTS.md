# Agent README

This is the technical entry point for reproducing, challenging or extending the four studies. The [visual overview](README.md) is for readers. Do not infer publication priority from a successful reproduction.

### Smooth Sums in three sentences

In Smooth Sums, you add one or more distinct 5-smooth numbers, meaning 1 or any product of 2s, 3s and 5s. Choose a ratio r > 1 and require the largest term to be at most r times the smallest. Is there a last positive integer you can’t make, and if so, how fast does it grow as r approaches 1 from above?

The [dedicated index](https://github.com/PavolKum/smooth-sums/blob/v1.2.0/results.json) includes the 6/5 cutoffs and distinguishes complete classifications from maximum-only theorems. The general growth question remains open.

## 1. Obtain the evidence

For the 4/3 result, use the self-contained [smooth-sums](smooth-sums/README.md) directory in this checkout. From that directory run `python -B replay.py` with Lean 4.24.0 on PATH. It needs no release assets. See the [formal statement](smooth-sums/Statement.lean), [proof](smooth-sums/Result.lean) and [verification guide](smooth-sums/VERIFY.md).

The [v1.3.0 release](https://github.com/PavolKum/research-notes/releases/tag/v1.3.0) mirrors the standalone 7/6 ZIP from [Smooth Sums v1.1.0](https://github.com/PavolKum/smooth-sums/releases/tag/v1.1.0). Extract it separately. Use Lean 4.24.0 and run `python -I -B source_replay.py --files` for integrity, then `python -I -B source_replay.py 4` for the complete kernel replay. Require `PASS ReplayResult 4851 modules`. The [index](https://github.com/PavolKum/smooth-sums/blob/v1.1.0/results.json) separates the exact 7/6 cutoff and ratio interval from the earlier conditional components. Only the inclusive 4/3 and 5/4 records classify the entire positive exception set. [Full instructions](https://github.com/PavolKum/smooth-sums/blob/v1.1.0/seven-six/README.md).

For the full portfolio at v1.3.0 use this checkout plus the [unchanged six.gz certificate](https://github.com/PavolKum/research-notes/releases/download/v1.1.0/six.gz) in `selection-17/lower/`, then run `python -I -B integrity.py` from the portfolio root. GitHub's automatic source archives omit that 118,908,727-byte file. The [first three studies](https://github.com/PavolKum/research-notes/releases/tag/v1.0.0) and the [complete v1.1.0 snapshot](https://github.com/PavolKum/research-notes/releases/tag/v1.1.0) remain available. For the earlier v1.1.0 snapshot download **research-notes-full.zip** and its detached SHA-256.

Verify the archive before extraction. In PowerShell 7 from the download directory, use

```powershell
$expected = ((Get-Content ./research-notes-full.zip.sha256 -Raw) -split '\s+')[0]
if ((Get-FileHash ./research-notes-full.zip -Algorithm SHA256).Hash -ne $expected) { throw 'Archive hash mismatch' }
Expand-Archive -LiteralPath ./research-notes-full.zip -DestinationPath ./fresh-review
Set-Location ./fresh-review/research-notes
python -I -B integrity.py
if ($LASTEXITCODE) { throw 'Incomplete or changed evidence' }
```

Use a new empty extraction for each independent run. The [manifest](SHA256SUMS) checks file contents, not authorship. Read the scripts before executing them. Keep assertions on, use local paths and run one CPU job at a time. Stop on any nonzero exit. Never count a timed-out search as an exclusion. Do not commit generated outputs.

## 2. Choose a question

| Study | First inspection | Full reproduction | What a pass establishes |
|---|---|---|---|
| [Close sums](smooth-sums/README.md) | [Exact condition](smooth-sums/Statement.lean) and [list](smooth-sums/exceptions.txt) | Rebuild eight Lean files and run six controls with replay.py | Exactly 1,547 positive integers fail at the closed ratio 4/3, ending at 85,211 |
| [Order-12 symmetry](g12/README.md) | [Coordinate convention](g12/convention.py) and [masks](g12/case27/MASKS.md) | Run both case directories as documented in the note | The specified group cannot preserve a packing of at least 334 planes |
| [Rank six of 17](selection-17/README.md) | [Argument](selection-17/lower/PROOF.md) and [Lean statement](selection-17/lean/Result.lean) | Rebuild Lean, check all three exclusions in C# and rerun with C++ | 29 is optimal under the stated model, subject to the external finite checks |
| [Cup simulation](grain-transport/README.md) | [Predeclared cases](grain-transport/contact/PLAN.md) | CPU reproduction plus separate summary audit | The claimed behaviours occur in these numerical tests |

### Quick checks from the root

```powershell
python -I -B smooth-sums/example.py --test
python -I -B g12/convention.py
python -I -B selection-17/lean/independent/check.py
python -I -B selection-17/lean/independent/controls.py
python -I -B grain-transport/observations/check.py
```

These are initial checks only. They skip both exhaustive geometry runs, the Lean kernel rebuilds, the smaller-instance exclusion trees and the controlled grain experiments.

## 3. Reproduction environment

| Verified | Environment | Coverage |
|---|---|---|
| 23–24 December 2026 | Windows 11, PowerShell 7, Python 3.14, GCC 15.2 via MSYS2, .NET SDK 8.0.428, runtime 8.0.34, Lean 4.24.0 | First three studies |
| 24 December 2026 | Windows 11 with Python 3.14 and offline Debian 12 with Python 3.11.2, both with Lean 4.24.0 | All eight close-sums modules, six negative controls and the example tests |
| 24 December 2026 | Debian 12, Python 3.11.2, GCC 12.5.0, system zlib | Fresh offline clone, coordinate check, graph and controls, cup replay and C++ selection exclusions |

The optional C++ selection checker needs zlib. The repository does not ship compilers or install dependencies. Python programs use the standard library. The case-26 search uses Windows resource counters. The full geometry and selection Lean replays were tested on Windows. The separate close-sums Lean proof was tested on both systems.

### Short reproducibility path for the first three studies

With Git, Python 3.10+ and a C++20 compiler on PATH, run the following in a fresh directory. On Debian the corresponding packages are git, python3 and g++. No release asset is needed for these initial checks.

```sh
set -e
git clone --branch v1.0.0 --depth 1 https://github.com/PavolKum/research-notes.git
cd research-notes
python3 -I -B g12/convention.py
python3 -I -B selection-17/lean/independent/check.py
python3 -I -B selection-17/lean/independent/controls.py
python3 -I -B grain-transport/observations/check.py
python3 -I -B grain-transport/replay.py
```

In the offline Debian test, the local clone, integrity check with the separately supplied certificate and these short checks took 14 seconds. Including the C++ exclusion replay took 47 seconds total. These observations exclude tool installation and internet download time. Expect 2,442 reachable strategy nodes and 72 uphill paths above 5 mm with no detachment.

* **Close sums.** Check that the exported integers equal E43.ex. E43.result must have no numerical hypotheses. Verify all six negative controls fire for the expected reason. The claim includes equality. It is not the strict version.
* **Geometry.** Allow roughly half an hour or more for both single-core searches. Compare the 34 case-26 ranges and 79 case-27 units with [the verification record](VERIFICATION.md). The wrappers can reuse output in the working directory. Reusing an output is a readback, not a fresh run. Any slower-machine subdivision needs exact endpoint reconciliation.
* **Selection.** The proof graph is regenerated and checked against its Lean terms. The [C# verifier](selection-17/lower/verify.cs) and [C++ reader](selection-17/lower/second.cpp) use the same [proof format](selection-17/lower/FORMAT.md). They have shared mathematical assumptions. Read [the reduction rules](selection-17/lower/METHOD.md). Neither reader is verified by Lean. The generating program is included for independent regeneration.
* **Fluid mechanics.** [Replay](grain-transport/replay.py) creates its own temporary directory. Thresholds for a one-step departure, a sloping path and sustained full-cup lift differ by design. Report those thresholds with every result. Keep the two timing denominators separate.

## 4. Review protocol

Record the release tag or commit, operating system, tool versions, exact commands, timeouts, output digests and controls. For a discrepancy, retain the smallest failing example and both expected and observed results. Distinguish an input mismatch, implementation error, mathematical counterexample and exhausted resources. The [priority review](PRIORITY.md) gives the reference set and open attribution questions.

Do not treat these as a global packing bound, a solution to median selection, or a recommendation about an actual drinking vessel. Keep private recordings outside the repository. See [licensing and attribution](NOTICE.md).

---

## Illustrated overview and further reading

## Smooth Sums · Distinct 5-smooth integers with bounded ratios

In Smooth Sums, you add one or more distinct 5-smooth numbers, meaning 1 or any product of 2s, 3s and 5s. Choose a ratio r > 1 and require the largest term to be at most r times the smallest. Is there a last positive integer you can’t make, and if so, how fast does it grow as r approaches 1 from above?

[![The last exception is 85,211. Nine exceptions above 50,000, then none after 85,211.](figures/smooth-sums.png)](smooth-sums/README.md)

At **4/3**, **85,211 fails** and **85,212 works** with just 41,472 + 43,740. Every larger integer has a sum of its own. Lean checks the entire list of 1,547 exceptions and the proof that it ends there.

Tighten the ratio from **4/3 to 5/4** and the last gap moves to **4,820,631**. Lean 4 proves the complete list of 72,206 exceptions at 5/4 too. This fixed-ratio problem is related to Erdős problem 123.

At **6/5**, the [last gap](https://github.com/PavolKum/smooth-sums/blob/v1.2.0/six-five/Reader65.lean) is **261,669,009** with equality allowed and **456,252,876** with equality forbidden.

At **7/6**, the last gap moves to **11,880,262,287**. Lean now proves that every larger integer works. The [Smooth Sums project](https://github.com/PavolKum/smooth-sums) also gives the exact range of inclusive rational bounds that preserve every attainable total. The complete 7/6 count remains outside the proof.

[4/3 preprint](https://doi.org/10.5281/zenodo.25615086) · [4/3 proof](smooth-sums/PROOF.md) · [Prior work](smooth-sums/PRIORITY.md) · [7/6 proof ZIP and checksum](https://github.com/PavolKum/research-notes/releases/tag/v1.3.0) · [Claim index](https://github.com/PavolKum/smooth-sums/blob/v1.1.0/results.json)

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
