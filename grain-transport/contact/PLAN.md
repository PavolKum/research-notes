# Frozen tests for the contact sampler

Freeze before any comparison. The input is a local manufactured field. The unit
of evaluation is one deterministic intervention on one grain at contact, with
no fitting to archives, no liquid time evolution and no sampled real motion.

## Fields

Use n as a scale index only, dx = 0.083 m / n. A flat wall is at b = 2 + phase
in cell units. Write h for physical height relative to it, r for physical radius.
At the original grain xy let the vertical speed be W f(h)/f(r), denoted w(h).
For h >= 0 use linear h, quadratic h², and saturating functions with x = h/L

- exp2 = 1 - exp(-x²)
- tanh2 = tanh(x²)
- square = (1 - exp(-x))²

Complete the field with horizontal velocity S h/r - 0.5 (X,Y) w'(h), where
X,Y are horizontal distances from the original grain, S the shear velocity at
r. This is divergence free. Linear w implies wall slip off axis and serves as a
numerical test. All others have zero wall velocity. Store w on open z faces,
zero below. Store tangential velocities as averages over the open height of
the side face, including the cut bottom layer. This makes the layer flux balance
exact in real arithmetic. It is an assumption about what the grid holds.
No hidden analytic values go to any sampler. Use unit SI except columns with
explicit suffixes. Nonzero spatial offsets probe interpolation in both axes.

## Cases

Development includes the supplied aligned probe (its exact float construction)
and basic controls. design.py defines the full matched evaluation matrix.
Hold out all main n values, nonzero phases, sizes, orientations, subcell positions,
and saturating lengths together. Include the aligned wall as a matched anchor.
Keep each physical profile and geometry fixed across n for threshold tests
except the phase, which is held fixed in cells relative to the moving wall.
The additional tilted-plane check is outside the domain of the flat correction.

At rest in the normal direction let D(U) be the actual drag coefficient in
1/s. Solve D(hypot(|S-v_xy|, W*)) W* = 9.81(1-1/1.59) in double precision.
Primary label is the projected update with the true centre velocities, zero
pressure acceleration and no neighbouring grains. Starting from contact, the
reference gap in m is dt² max(0, D W - wet gravity)/(1+dt D).
The band is ±10% of W*, in speed. The main table uses 0.55, 0.88, 1.12 and
1.50 times W* only, equal negatives and positives. Show 0.94, 1, 1.06
separately. Reversal and still, and fixed low-speed sweeps, stay separate.
Count a detachment only for a post-step local vertical gap > 0.005 µm (5 nm).
Report also positive normal velocity, the force margin and continuous errors.
This threshold is for floating point resolution, far below the 5 mm counter.

## Variants and rejection

1. Original grain kernel.
2. Same vertical multiplier as the existing horizontal multiplier. Apply the
   matching feedback weight.
3. On locally horizontal beds only, use the actual first wet face and interpolate
   reciprocal speed against inverse height to power p, p in [1,2], estimated
   from three open faces. Equivalently w = h^p/(a + c h^p) on a signed monotone
   branch, with a constrained wall extrapolation. Use the cut-face centroids
   for tangential velocity. Keep pressure sampling unchanged in all three.
   Deposit using the same frozen weights as the velocity read. See stencil.h.

Reject a general fix on any out-of-band mistake, loss of a control or failure
of the equal-grid counterexample. Compare absolute threshold error in mm/s by
matched refinement (not just pooled averages). Require decreasing mean error
and report individual regressions. Use 4 mm/s absolute normal error as a second
screen at speeds up to 0.2 m/s. Show both a common point/read cap and a
stricter cap including the input faces. Use 10% horizontal drift change on a
moving slope control and provide absolute differences. No thresholds are
physical validation criteria. No retuning upon seeing held-out outcomes.

Independently challenge identifiability with two smooth no-slip monotone fields
that saturate at the first open face. Choose the centre halfway there with
values 0.8 and 1.2 times W*. Require identical stored input arrays including
horizontal averages, opposite analytic classifications, and identical outputs
per sampler. Separate pressure, feedback, horizontal travel, uphill contact and
sustained clearance controls from the primary score. No claims about a live cup.
