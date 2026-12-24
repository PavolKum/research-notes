# Agent README

This is the technical entry point for reproducing, challenging or extending the three studies. The [visual overview](README.md) is for readers. Do not infer publication priority from a successful reproduction.

## 1. Obtain the evidence

Use the [versioned release](https://github.com/PavolKum/research-notes/releases/tag/v1.0.0). Download **research-notes-full.zip** and its detached SHA-256. GitHub's automatic source archives omit `selection-17/lower/six.gz`, the 118,908,727-byte lower-bound certificate. The full ZIP includes it. A checkout can instead use the separate release attachment `six.gz` in that directory.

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
| [Order-12 symmetry](g12/README.md) | [Coordinate convention](g12/convention.py) and [masks](g12/case27/MASKS.md) | Run both case directories as documented in the note | The specified group cannot preserve a packing of at least 334 planes |
| [Rank six of 17](selection-17/README.md) | [Argument](selection-17/lower/PROOF.md) and [Lean statement](selection-17/lean/Result.lean) | Rebuild Lean, check all three exclusions in C# and rerun with C++ | 29 is optimal under the stated model, subject to the external finite checks |
| [Cup simulation](grain-transport/README.md) | [Predeclared cases](grain-transport/contact/PLAN.md) | CPU reproduction plus separate summary audit | The claimed behaviours occur in these numerical tests |

### Quick checks from the root

```powershell
python -I -B g12/convention.py
python -I -B selection-17/lean/independent/check.py
python -I -B selection-17/lean/independent/controls.py
python -I -B grain-transport/observations/check.py
```

These are initial checks only. They skip both exhaustive geometry runs, the Lean kernel rebuild, the smaller-instance exclusion trees and the controlled grain experiments.

## 3. Reproduction environment

| Verified | Environment | Coverage |
|---|---|---|
| 23–24 December 2026 | Windows 11, PowerShell 7, Python 3.14, GCC 15.2 via MSYS2, .NET SDK 8.0.428, runtime 8.0.34, Lean 4.24.0 | All three studies |
| 24 December 2026 | Debian 12, Python 3.11.2, GCC 12.5.0, system zlib | Fresh offline clone, coordinate check, graph and controls, cup replay and C++ selection exclusions |

The optional C++ selection checker needs zlib. The repository does not ship compilers or install dependencies. Python programs use the standard library. The case-26 search uses Windows resource counters. Do not assume that the full geometry or Lean toolchain was tested on Linux.

### Short reproducibility path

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

* **Geometry.** Allow roughly half an hour or more for both single-core searches. Compare the 34 case-26 ranges and 79 case-27 units with [the verification record](VERIFICATION.md). The wrappers can reuse output in the working directory. Reusing an output is a readback, not a fresh run. Any slower-machine subdivision needs exact endpoint reconciliation.
* **Selection.** The proof graph is regenerated and checked against its Lean terms. The [C# verifier](selection-17/lower/verify.cs) and [C++ reader](selection-17/lower/second.cpp) use the same [proof format](selection-17/lower/FORMAT.md). They have shared mathematical assumptions. Read [the reduction rules](selection-17/lower/METHOD.md). Neither reader is verified by Lean. The generating program is included for independent regeneration.
* **Fluid mechanics.** [Replay](grain-transport/replay.py) creates its own temporary directory. Thresholds for a one-step departure, a sloping path and sustained full-cup lift differ by design. Report those thresholds with every result. Keep the two timing denominators separate.

## 4. Review protocol

Record the release tag or commit, operating system, tool versions, exact commands, timeouts, output digests and controls. For a discrepancy, retain the smallest failing example and both expected and observed results. Distinguish an input mismatch, implementation error, mathematical counterexample and exhausted resources. The [priority review](PRIORITY.md) gives the reference set and open attribution questions.

Do not treat these as a global packing bound, a solution to median selection, or a recommendation about an actual drinking vessel. Keep private recordings outside the repository. See [licensing and attribution](NOTICE.md).
