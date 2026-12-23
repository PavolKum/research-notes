# Climbing and detachment in a moving cup

![One simulated path rises 10.61 mm along a slope while the grain keeps touching the bed. The drawing is schematic.](../figures/grain.png)

**Question.** Could a shaped bottom help a gentle swirl pick up sugar? We found a measurement problem before reaching a design answer. A grain's height above the table, its clearance above a surface and its distance from the centre of the cup can change independently.

## What the simulations show

### A grain can rise without lifting off

The [slope test](slope/study.cpp) uses a manufactured flow, one sphere and a plane. The clearance of a sphere is the perpendicular distance from its centre to the plane minus its radius. Subtracting a radius from the vertical height gives a different answer on a slope.

In the reference update, 72 of 96 uphill paths gained more than 5 mm over 0.25 seconds. The largest rise was 10.61 mm. None detached. The reference stayed down in all 96 reversed cases, while the original update detached in eight. All 96 positive pressure controls detached. These checks use a 10 nm gap threshold. The diagram shows the geometry and the largest measured rise. The intermediate circles illustrate motion rather than sampled frames.

### A plausible correction can still make the wrong decision

The [contact study](contact/PLAN.md) compares a single numerical update with the same force law supplied with the analytic flow velocity at the grain centre. The score uses a 5 nm gap threshold, distinct from the 5 mm transport measure in the archived simulations. The 3,360 cases per method comprise 1,680 expected departures and 1,680 expected contacts outside the predeclared onset band.

| How the update samples the near-wall flow | Wrong decisions | Share |
|---|---:|---:|
| Original | 1,228 | 36.5% |
| Extra vertical damping | 978 | 29.1% |
| Reconstructed profile | 222 | 6.6% |

The reconstruction missed the acceptance criterion. More fundamentally, the [paired-profile control](contact/checks.h) constructs two smooth profiles with identical stored grid data and different reference decisions. A deterministic method using only those stored values must give the same answer to both. The frequency of such situations in a physical cup is unknown.

## What the archived full-cup runs add

Across 22 loaded runs of a single solver revision, 601 grains per run, the centre share reached 54.077%. The greatest recorded clearance was just 3.6331 micrometres. No grain registered any time over 5 mm of local clearance. These runs reused grains, seeds and motions. They are not 13,222 independent physical observations. One failed a separate dye check. The original 34-case audit also contained six spin controls, four earlier-source loaded runs and two rim failures. Those 12 are excluded from this summary.

| Experiment | Matched pairs | Baseline | Variant | Interpretation |
|---|---:|---:|---:|---|
| 108 versus 76 pressure iterations | 3 | 73.26 s | 55.13 s | 24.7% less solver-loop time on calibrated straight paths only |
| Cache geometry at fixed 108 iterations | 6 | 149.21 s | 146.39 s | 1.9% less warm elapsed time, within run variability |

The timing experiments cover different work. Both include pacing. Only the second includes setup after warm-up. Its mean paired difference was 0.47 s with a 1.30 s sample standard deviation. The first experiment used the 32-cell glass, 0.5 g load and 0°, 27°, 45° straight motions. Neither experiment demonstrates accurate physical lift. We kept caching off by default.

## Reproduce

From this directory, with Python 3.10+ and g++ on PATH, run

```powershell
python -I -B replay.py
python -I -B observations/check.py
```

The first command builds the CPU code in a fresh temporary directory. It uses C++20 with floating-point contraction disabled. It runs both controlled experiments, checks the reference scores, exercises a lift control and verifies that removing a matrix row fails. The files ending in `.inc` are frozen host-side kernel extracts. No CUDA runtime, private footage or online service is needed.

The second command recomputes counts and paired timing statistics from numerical summaries. It cannot regenerate the GPU trajectories. Camera files, raw motion inputs and device logs remain outside this package. The results are numerical checks, with no physical calibration or measurement of dissolved mass.

## What would change the design decision?

Measure the two-axis drive and distinguish sliding, true separation, and time spent in the bulk liquid. First compare analytic profiles with a near-wall reference that resolves the vertical layer. Only then compare a plain glass, ribs, taper and their combination under matched forcing and fill. A physical dissolution measurement must test the actual goal.
