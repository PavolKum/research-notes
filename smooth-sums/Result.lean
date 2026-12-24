import Statement
import Start
import Lower
import Upper

set_option autoImplicit false
namespace E43

/-- All positive integers, closed ratio 4/3. The list is explicit in Shared.lean. -/
theorem classification (n : Nat) (pos : 0 < n) : Fits n ↔ n ∉ ex := by
  rw [specification n pos]
  constructor
  · intro fit bad
    exact lower n bad fit
  · intro good
    by_cases h : n ≤ 21321295
    · exact upper n pos h good
    exact large n (by omega)

/-- The cutoff is sharp: every number at or above 85212 works, its predecessor fails. -/
theorem cutoff : (∀ n : Nat, 85212 ≤ n → Fits n) ∧ ¬ Fits 85211 := by
  obtain ⟨_,_,mem,lim⟩ := count
  constructor
  · intro n h
    apply (classification n (by omega)).mpr
    intro e
    have := lim n e
    omega
  · exact fun f => (classification 85211 (by decide)).mp f mem

/-- Complete classification with cardinality and maximal exception. -/
theorem result :
    (∀ n : Nat, 0 < n → (Fits n ↔ n ∉ ex)) ∧ ex.Nodup ∧ ex.length = 1547 ∧
    85211 ∈ ex ∧ (∀ n ∈ ex, n ≤ 85211) := ⟨classification,count⟩

#print Fits
#check classification
#check cutoff
#check result
#print axioms specification
#print axioms large
#print axioms lower
#print axioms upper
#print axioms count
#print axioms classification
#print axioms cutoff
#print axioms result
end E43
