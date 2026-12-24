# Sources, licensing and scope

Code and proofs were produced and checked by AI systems. Directed by Pavol Kumorovitz.

## Licensing

The [MIT license](LICENSE) covers the original software and documentation. Original numerical datasets, proof certificates and illustrations are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Suggested credit for those materials is “Pavol Kumorovitz, Research notes, 2026” with a link to this repository. These terms apply to the project's own contributions only.

## Provenance

* **Close sums.** The [paper](smooth-sums/four-thirds.pdf), source, Lean proofs and programs were developed for this note. The list is an exact mathematical enumeration. [Earlier results and the doubling method](smooth-sums/PRIORITY.md) are credited in the paper. No external proof files, article text or copies of third-party papers are bundled.
* **Geometry.** The matrices in `g12/case27/data/inputs` are transcriptions of mathematical inputs from [Heinlein, Kiermaier, Kurz and Wassermann, Appendix B](https://arxiv.org/pdf/1708.06224#page=14). Their classification supplies the external premise for the order-nine corollary. The generators for the group of order 12 are on page 16. The incidence representations, enumeration inputs, omission masks, tests and counters are local computational artifacts. See the [replay guide](g12/README.md).
* **Selection.** The inequality is attributed to Schönhage in [Knuth's change file](https://www-cs-faculty.stanford.edu/~knuth/err3-1e.ps.gz). The comparison bounds were checked against [Dörrer et al.](https://doi.org/10.4230/LIPIcs.SEA.2025.16) and [Cremer](https://arxiv.org/abs/2610.18740). The strategy, Lean terms and negative certificates in this distribution were generated locally. The earlier published strategy and third-party executables are not bundled. See [the priority review](PRIORITY.md) for the limits of these claims.
* **Grain transport.** The CPU kernels are local extracts and adaptations of experimental grain-update code. The manufactured fields, grid cases and controls are synthetic. The three CSVs in `grain-transport/observations` are aggregate measurements from previous simulation experiments. They allow a recount of the summaries. They cannot recreate the underlying full-cup runs. No source footage, raw motion samples, per-step GPU traces or private machine logs are included.
* **Illustrations.** The 5-smooth figure plots the actual exceptions above 50,000. The other diagrams are original schematics. They illustrate the claims without depicting measured particle trajectories or actual geometric configurations.

## External tools

The distribution contains no compiler or third-party runtime binary. Install the required tools independently. Python and its standard library, PowerShell, .NET, Lean and Std, GCC with libstdc++ and Windows headers, and zlib are external dependencies. Versions, platforms and limitations are listed in the [agent README](README-AGENTS.md). Upstream references, dependencies and any third-party rights remain subject to their own terms.
