import Ray
namespace E43
open Close
set_option autoImplicit false
set_option maxHeartbeats 3000000
def O (B D a : Nat) := Smooth a ∧ B ≤ a*D ∧ 3*(a*D) ≤ 4*B ∧ a%2=1
def Three (B D : Nat) := ∃ a b c, a < b ∧ b < c ∧ O B D a ∧ O B D b ∧ O B D c
theorem tripleBase (B D : Nat) (_hd : 0 < D)
    (lo : 120000000*D ≤ B) (hi : B ≤ 360000000*D) : Three B D := by
  by_cases h0 : B ≤ 129140163*D
  · refine ⟨129140163,146484375,158203125,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h1 : B ≤ 146484375*D
  · refine ⟨146484375,158203125,170859375,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h2 : B ≤ 158203125*D
  · refine ⟨158203125,170859375,184528125,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h3 : B ≤ 170859375*D
  · refine ⟨170859375,184528125,199290375,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h4 : B ≤ 184528125*D
  · refine ⟨184528125,199290375,215233605,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h5 : B ≤ 199290375*D
  · refine ⟨199290375,215233605,244140625,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h6 : B ≤ 215233605*D
  · refine ⟨215233605,244140625,263671875,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h7 : B ≤ 244140625*D
  · refine ⟨244140625,263671875,284765625,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h8 : B ≤ 263671875*D
  · refine ⟨263671875,284765625,307546875,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h9 : B ≤ 284765625*D
  · refine ⟨284765625,307546875,332150625,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h10 : B ≤ 307546875*D
  · refine ⟨307546875,332150625,358722675,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h11 : B ≤ 332150625*D
  · refine ⟨332150625,358722675,387420489,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h12 : B ≤ 358722675*D
  · refine ⟨358722675,387420489,439453125,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  by_cases h13 : B ≤ 387420489*D
  · refine ⟨387420489,439453125,474609375,by decide,by decide,?_,?_,?_⟩
    all_goals exact ⟨marked (k:=30) (by decide +kernel),by omega,by omega,by decide⟩
  omega

theorem threeMul {B D a : Nat} (h : O B (D+D+D) a) : O B D (a+a+a) := by
  obtain ⟨s,l,u,p⟩ := h
  simp only [Nat.mul_add] at l u
  exact ⟨.three s,by simp only [Nat.add_mul];omega,by simp only [Nat.add_mul];omega,by omega⟩

theorem threeAny (B D k : Nat) (hd : 0<D) (lo : 120000000*D ≤ B)
    (hi : B ≤ 360000000*D*3^k) : Three B D := by
  induction k generalizing D with
  | zero => exact tripleBase B D hd lo (by simpa using hi)
  | succ k ih =>
    by_cases h : B ≤ 360000000*D
    · exact tripleBase B D hd lo h
    have hu : B ≤ 360000000*(D+D+D)*3^k := by
      rw [Nat.pow_succ,← Nat.mul_assoc] at hi
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    obtain ⟨a,b,c,ab,bc,ha,hb,hc⟩ := ih (D+D+D) (by omega) (by omega) hu
    exact ⟨_,_,_,by omega,by omega,threeMul ha,threeMul hb,threeMul hc⟩

theorem supply (B : Nat) (h : 120000000 ≤ B) :
    ∃ a b c, a<b ∧ b<c ∧ OddIn B a ∧ OddIn B b ∧ OddIn B c := by
  have t := threeAny B 1 B (by decide) (by omega) (by
    have := Nat.lt_two_pow_self (n:=B)
    have h' : 2^B ≤ 3^B := Nat.pow_le_pow_left (by decide) B
    omega)
  simpa only [Three,O,OddIn,InBand,Nat.mul_one,and_assoc] using t

theorem run (m k : Nat) (lo : 21321295 ≤ m) (B x y : Nat) (big : 60000000 ≤ B)
    (gap : 2*x+3*B ≤ y) (r : Reached B x y) (limit : m ≤ y+k) : Weak m 4 3 := by
  induction k generalizing B x y with
  | zero => exact r.2 m lo (by omega)
  | succ k ih =>
    obtain ⟨a,b,c,ab,bc,ha,hb,hc⟩ := supply (2*B) (by omega)
    exact ih (2*B) (2*x+a) (2*y+b+c) (by omega) (by omega)
      (tripleStep r gap a b c ab bc ha hb hc) (by omega)
end E43
