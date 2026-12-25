module

public import Shared

@[expose] public section


set_option autoImplicit false
namespace E43
open Close

/-- A direct specification, independent of the particular representation of
    smoothness used in the checker. A one-element list is allowed. -/
def Fits (n : Nat) : Prop :=
  ∃ xs : List Nat, xs ≠ [] ∧ xs.Nodup ∧ xs.sum = n ∧
    (∀ v ∈ xs, ∃ i j k : Nat, v = 2^i * 3^j * 5^k) ∧
    (∀ u ∈ xs, ∀ v ∈ xs, 3*u ≤ 4*v)

theorem powers (n : Nat) : Smooth n ↔ ∃ i j k : Nat, n = 2^i * 3^j * 5^k := by
  constructor
  · intro hn
    induction hn with
    | one => exact ⟨0,0,0,rfl⟩
    | two _ ih =>
      obtain ⟨i,j,k,rfl⟩ := ih
      exact ⟨i+1,j,k,by rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul,Nat.add_mul]⟩
    | three _ ih =>
      obtain ⟨i,j,k,rfl⟩ := ih
      refine ⟨i,j+1,k,?_⟩
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 3,Nat.mul_assoc 3]
      omega
    | five _ ih =>
      obtain ⟨i,j,k,rfl⟩ := ih
      exact ⟨i,j,k+1,by rw [Nat.pow_succ,← Nat.mul_assoc _ (5^k) 5,Nat.mul_comm 5]⟩
  · rintro ⟨i,j,k,rfl⟩
    have a : Smooth (2^i) := by
      induction i with
      | zero => exact .one
      | succ i ih => rw [Nat.pow_succ,Nat.mul_two]; exact .two ih
    have b : Smooth (2^i*3^j) := by
      induction j with
      | zero => simpa
      | succ j ih =>
        rw [Nat.pow_succ,← Nat.mul_assoc]
        have e := Smooth.three ih
        rwa [show 2^i*3^j*3=2^i*3^j+2^i*3^j+2^i*3^j by omega]
    induction k with
    | zero => simpa
    | succ k ih => rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 5]; exact .five ih

theorem specification (n : Nat) (pos : 0 < n) : Fits n ↔ Weak n 4 3 := by
  constructor
  · rintro ⟨xs,_,nd,s,sm,ratio⟩
    exact ⟨xs,nd,s,fun v hv => (powers v).mpr (sm v hv),ratio⟩
  · rintro ⟨xs,nd,s,sm,ratio⟩
    refine ⟨xs,?_,nd,s,fun v hv => (powers v).mp (sm v hv),ratio⟩
    intro e
    subst xs
    simp at s
    omega
end E43
