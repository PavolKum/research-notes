module

public import Result

public section
set_option autoImplicit false
namespace FourThirds

/-- Exactly 1,547 positive integers cannot be represented by a nonempty sum of
distinct 5-smooth integers with largest at most four thirds of smallest.
The maximum exception is 85,211. The witness is a list without repetitions.
Its order is immaterial. The equivalence fixes its membership for every
positive integer. The cardinality and maximum here concern positive integers only. -/
theorem classification :
    ∃ E : List Nat, E.Nodup ∧ E.length = 1547 ∧ 85211 ∈ E ∧
    (∀ n ∈ E, 1 ≤ n ∧ n ≤ 85211) ∧
    (∀ n : Nat, 0 < n → ((∃ xs : List Nat, xs ≠ [] ∧ xs.Nodup ∧ xs.sum = n ∧
        (∀ v ∈ xs, ∃ i j k : Nat, v = 2^i * 3^j * 5^k) ∧
        (∀ u ∈ xs, ∀ v ∈ xs, 3*u ≤ 4*v)) ↔ n ∉ E)) := by
  obtain ⟨eqv, nd, len, last, _⟩ := E43.result
  exact ⟨E43.ex, nd, len, last, E43.LowerAux.bound, eqv⟩

/-- The first point after the last failure is 85,212. The closed inequality
allows equality. In particular 3 + 4 is admissible for 7. -/
theorem cutoff :
    (∀ n : Nat, 85212 ≤ n → (∃ xs : List Nat, xs ≠ [] ∧ xs.Nodup ∧ xs.sum = n ∧
        (∀ v ∈ xs, ∃ i j k : Nat, v = 2^i * 3^j * 5^k) ∧
        (∀ u ∈ xs, ∀ v ∈ xs, 3*u ≤ 4*v))) ∧
    ¬ (∃ xs : List Nat, xs ≠ [] ∧ xs.Nodup ∧ xs.sum = 85211 ∧
        (∀ v ∈ xs, ∃ i j k : Nat, v = 2^i * 3^j * 5^k) ∧
        (∀ u ∈ xs, ∀ v ∈ xs, 3*u ≤ 4*v)) := E43.cutoff

end FourThirds
