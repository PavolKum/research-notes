import Audit
import Part5

set_option autoImplicit false
namespace Result
open Audit Selection Certificate

/-- The three exclusions are the only numerical hypotheses. -/
theorem sixthTrees (h14 : Needs 14 5 23) (h15a : Needs 15 4 23) (h15b : Needs 15 6 26) :
    Needs 17 6 29 ∧ Achieves 17 6 29 :=
  sixthExactFrom15 h14 h15a h15b sixthUpper

/-- Even arbitrary-state policies with only pointwise termination have this
optimum. At least one correct policy has an actual input of cost exactly 29. -/
theorem sixth (h14 : AtLeast 14 5 23) (h15a : AtLeast 15 4 23) (h15b : AtLeast 15 6 26) :
    Optimum 17 6 29 ∧ ¬ AtMost 17 6 28 :=
  exact6 h14 h15a h15b (bounded_iff.mpr sixthUpper)

/-- No numerical hypotheses are used by the upper half. -/
theorem upperOnly : AtMost 17 6 29 := bounded_iff.mpr sixthUpper

/-- This lower implication uses a distinct small-instance hypothesis. -/
theorem medianExcludes29 (h15 : AtLeast 15 8 27) : ¬ AtMost 17 9 29 :=
  fun h => ninthNot29 (hard_iff.mp h15) (bounded_iff.mp h)

theorem median (h15 : AtLeast 15 8 27) (upper : AtMost 17 9 31) :
    Optimum 17 9 30 ∨ Optimum 17 9 31 := (median9 h15 upper).1

#check sixthTrees
#check sixth
#check upperOnly
#check medianExcludes29
#check median
#print axioms sixthTrees
#print axioms sixth
#print axioms upperOnly
#print axioms medianExcludes29
#print axioms median

end Result
