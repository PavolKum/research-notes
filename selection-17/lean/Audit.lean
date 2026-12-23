import Selection

/-!
Independent checks of the comparison model. The replay compiles the vendored
Selection.lean in a fresh directory before checking this file.
No finite state space, total running-time bound, or discipline on unreachable
states is required of a correct machine. Every actual query is strict and legal.
-/
set_option autoImplicit false
namespace Audit
open Selection

inductive Op (σ : Type) where
  | ret (out : Key)
  | ask (x y : Key) (yes no : σ)

structure Machine where
  State : Type
  start : State
  next : State → Op State

/-- Only the truth value of the comparison selects the next state. -/
inductive Run (n : Nat) (m : Machine) (s : Order) : m.State → Key → Nat → Prop
  | stop {q x} (h : m.next q = .ret x) : Run n m s q x 0
  | ask {q x y l u a d} (h : m.next q = .ask x y l u)
      (hx : x < n) (hy : y < n) (ne : x ≠ y)
      (rest : Run n m s (if s x < s y then l else u) a d) : Run n m s q a (d+1)

variable {n r b d c x y : Nat} {s t : Order} {m : Machine} {q p : m.State}

theorem Run.deterministic (h : Run n m s q x c) (k : Run n m s q y d) :
    x = y ∧ c = d := by
  induction h generalizing y d with
  | stop e =>
    cases k with
    | stop f => rw [e] at f; cases f; exact ⟨rfl,rfl⟩
    | ask f => rw [e] at f; contradiction
  | ask e _ _ _ _ ih =>
    cases k with
    | stop f => rw [e] at f; contradiction
    | ask f _ _ _ rest =>
      rw [e] at f
      cases f
      obtain ⟨a,hc⟩ := ih rest
      exact ⟨a,congrArg Nat.succ hc⟩

theorem Run.onOrder (h : Run n m s q x c)
    (same : ∀ i, i < n → ∀ j, j < n → (s i < s j ↔ t i < t j)) :
    Run n m t q x c := by
  induction h with
  | stop e => exact .stop e
  | @ask q a b l u v d e ha hb ne _ ih =>
    refine .ask e ha hb ne ?_
    simpa only [same a ha b hb] using ih

def Correct (n r : Nat) (m : Machine) : Prop :=
  ∀ s, Valid (List.range n) s →
    ∃ x c, Run n m s m.start x c ∧ x < n ∧ s x = r

def AtMost (n r b : Nat) : Prop :=
  ∃ m : Machine, ∀ s, Valid (List.range n) s →
    ∃ x c, Run n m s m.start x c ∧ x < n ∧ s x = r ∧ c ≤ b

def AtLeast (n r b : Nat) : Prop :=
  ∀ m : Machine, Correct n r m →
    ∃ s, Valid (List.range n) s ∧ ∃ x c, Run n m s m.start x c ∧ b ≤ c

/-- Unfold any machine to fuel d. Garbage queries become inert leaves. -/
def cut (n : Nat) (m : Machine) : Nat → m.State → Tree
  | 0, q => match m.next q with
    | .ret a => .leaf a
    | .ask .. => .leaf 0
  | d+1, q => match m.next q with
    | .ret a => .leaf a
    | .ask a b l u =>
      if a < n ∧ b < n ∧ a ≠ b then .ask a b (cut n m d l) (cut n m d u)
      else .leaf 0

theorem legalCut (n : Nat) (m : Machine) (d : Nat) (q : m.State) :
    (cut n m d q).legal (List.range n) := by
  induction d generalizing q with
  | zero => cases e : m.next q <;> simp [cut,e,Tree.legal]
  | succ d ih =>
    cases e : m.next q with
    | ret a => simp [cut,e,Tree.legal]
    | ask a b l u =>
      by_cases ha : a < n ∧ b < n ∧ a ≠ b
      · simp only [cut,e,if_pos ha]
        exact ⟨List.mem_range.mpr ha.1, List.mem_range.mpr ha.2.1, ih l, ih u⟩
      · simp [cut,e,ha,Tree.legal]

theorem Run.realized (h : Run n m s q x c) (hb : c ≤ d) :
    (cut n m d q).run s = x ∧ (cut n m d q).cost s = c := by
  induction h generalizing d with
  | stop e => cases d <;> simp [cut,e,Tree.run,Tree.cost]
  | @ask q a b l u v k e ha hb' ne _ ih =>
    cases d with
    | zero => omega
    | succ d =>
      have hr := ih (Nat.le_of_succ_le_succ hb)
      have good : a < n ∧ b < n ∧ a ≠ b := ⟨ha,hb',ne⟩
      by_cases eab : s a < s b <;>
        simp only [cut,e,if_pos good,Tree.run,Tree.cost,eab,↓reduceIte,
          Nat.succ.injEq] at hr ⊢ <;> exact hr

/-- Source trees allow self-comparisons. Skip those nodes for free. -/
def instruction : Tree → Op Tree
  | .leaf a => .ret a
  | .ask a b l u => if a = b then instruction u else .ask a b l u

def machine (root : Tree) : Machine := ⟨Tree, root, instruction⟩

theorem Run.sameNext (h : Run n m s q x c) (e : m.next p = m.next q) :
    Run n m s p x c := by
  cases h with
  | stop f => exact .stop (e.trans f)
  | ask f a b ne rest => exact .ask (e.trans f) a b ne rest

theorem strictify (root w : Tree) (leg : w.legal (List.range n)) (s : Order) :
    ∃ c, Run n (machine root) s w (w.run s) c ∧ c ≤ w.cost s := by
  induction w with
  | leaf a => exact ⟨0,.stop rfl,Nat.le_refl _⟩
  | ask a b l u il iu =>
    obtain ⟨ha,hb,hl,hu⟩ := leg
    by_cases same : a = b
    · subst b
      obtain ⟨k,hk,hc⟩ := iu hu
      simp only [Tree.run,Tree.cost,if_neg (Nat.lt_irrefl _)]
      refine ⟨k,hk.sameNext ?_,Nat.le_succ_of_le hc⟩
      change instruction (.ask a a l u) = instruction u
      simp [instruction]
    have eq : (machine root).next (.ask a b l u) = .ask a b l u := by
      change instruction (.ask a b l u) = .ask a b l u
      simp [instruction,same]
    by_cases h : s a < s b
    · obtain ⟨k,hk,hc⟩ := il hl
      simp only [Tree.run,Tree.cost,if_pos h]
      refine ⟨k+1,.ask eq (List.mem_range.mp ha) (List.mem_range.mp hb) same ?_,
        Nat.succ_le_succ hc⟩
      rw [if_pos h]
      exact hk
    · obtain ⟨k,hk,hc⟩ := iu hu
      simp only [Tree.run,Tree.cost,if_neg h]
      refine ⟨k+1,.ask eq (List.mem_range.mp ha) (List.mem_range.mp hb) same ?_,
        Nat.succ_le_succ hc⟩
      rw [if_neg h]
      exact hk

theorem bounded_iff : AtMost n r b ↔ Achieves n r b := by
  constructor
  · rintro ⟨m,hm⟩
    apply upper_iff.mp
    apply Witness.can (t := cut n m b m.start)
    refine ⟨legalCut _ _ _ _,?_⟩
    intro s hs _
    obtain ⟨x,c,h,hx,he,hb⟩ := hm s hs
    obtain ⟨a,b'⟩ := h.realized hb
    rw [a,b']
    exact ⟨⟨List.mem_range.mpr hx,he⟩,hb⟩
  · rintro ⟨w,⟨hl,hw⟩,bound⟩
    refine ⟨machine w,fun s hs => ?_⟩
    obtain ⟨c,h,hc⟩ := strictify w w hl s
    exact ⟨_,c,h,List.mem_range.mp (hw s hs).1,(hw s hs).2,Nat.le_trans hc (bound s hs)⟩

theorem hard_iff : AtLeast n r b ↔ Needs n r b := by
  constructor
  · intro h w hw
    have ok : Correct n r (machine w) := by
      intro s hs
      obtain ⟨c,a,_⟩ := strictify w w hw.1 s
      exact ⟨_,c,a,List.mem_range.mp (hw.2 s hs).1,(hw.2 s hs).2⟩
    obtain ⟨s,hs,x,c,a,hb⟩ := h _ ok
    obtain ⟨_,run,le⟩ := strictify w w hw.1 s
    rw [← (a.deterministic run).2] at le
    exact ⟨s,hs,Nat.le_trans hb le⟩
  · intro h m hm
    by_cases e : b = 0
    · have hv : Valid (List.range n) (descending (List.range n)) := descValid List.nodup_range
      obtain ⟨x,c,u,_⟩ := hm _ hv
      exact ⟨_,hv,x,c,u,e ▸ Nat.zero_le _⟩
    apply Classical.byContradiction
    intro bad
    apply incompatible h (by omega : b-1 < b)
    apply bounded_iff.mp
    refine ⟨m,fun s hs => ?_⟩
    obtain ⟨x,c,a,hx,he⟩ := hm s hs
    have hc : ¬ b ≤ c := fun le => bad ⟨s,hs,x,c,a,le⟩
    exact ⟨x,c,a,hx,he,by omega⟩

end Audit

namespace Audit
open Selection
variable {K L : List Key} {s t : Order} {i j r n x y : Nat}

/-- A comparison table on positions. Only its restriction to K matters. -/
abbrev Rel := Key → Key → Bool

structure Strict (K : List Key) (f : Rel) : Prop where
  irr : ∀ x ∈ K, f x x = false
  trans : ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, f x y → f y z → f x z
  total : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f x y ∨ f y x

def rank (K : List Key) (f : Rel) (x : Key) := (K.filter (fun y => f y x)).length + 1
def reads (s : Order) : Rel := fun i j => decide (s i < s j)

private theorem fullMap (K L : List Key) (f : Order)
    (len : K.length = L.length) (nd : K.Nodup)
    (inside : ∀ x ∈ K, f x ∈ L)
    (inj : ∀ x ∈ K, ∀ y ∈ K, f x = f y → x = y) : (K.map f).Perm L := by
  induction K generalizing L with
  | nil =>
    have emp := List.length_eq_zero_iff.mp len.symm
    simp [emp]
  | cons a K ih =>
    obtain ⟨l,u,rfl⟩ := List.append_of_mem (inside a List.mem_cons_self)
    have p := List.perm_middle (a := f a) (l₁ := l) (l₂ := u)
    obtain ⟨ha,hk⟩ := List.nodup_cons.mp nd
    rw [p.length_eq, List.length_cons,List.length_cons] at len
    refine (List.Perm.cons _ (ih (l ++ u) (Nat.succ.inj len) hk ?_ ?_)).trans p.symm
    · intro x hx
      have hm := List.mem_cons_of_mem a hx
      apply (List.mem_cons.mp (p.mem_iff.mp (inside x hm))).resolve_left
      intro e
      exact ha ((inj x hm a List.mem_cons_self e) ▸ hx)
    · exact fun x hx y hy => inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

private theorem properFilter {p : Key → Bool} (hx : x ∈ K) (hp : p x = false) :
    (K.filter p).length < K.length := by
  have sub : (K.filter p).Sublist K := List.filter_sublist
  have h := sub.length_le
  have diff : (K.filter p).length ≠ K.length := by
    intro he
    have := List.filter_eq_self.mp (sub.eq_of_length he) x hx
    rw [hp] at this
    contradiction
  omega

variable {f : Rel}

theorem Strict.less (h : Strict K f) (hx : x ∈ K) (hy : y ∈ K) (lt : f x y) :
    rank K f x < rank K f y := by
  have e : (K.filter (fun z => f z y)).filter (fun z => f z x) =
      K.filter (fun z => f z x) := by
    rw [List.filter_filter]
    refine List.filter_congr ?_
    intro z hz
    by_cases hz' : f z x
    · simp [hz', h.trans z hz x hx y hy hz' lt]
    · simp [hz']
  have hm : x ∈ K.filter (fun z => f z y) := List.mem_filter.mpr ⟨hx,lt⟩
  have hs := properFilter (p := fun z => f z x) hm (h.irr x hx)
  rw [e] at hs
  exact Nat.succ_lt_succ hs

theorem Strict.rankOrder (h : Strict K f) (hx : x ∈ K) (hy : y ∈ K) :
    f x y ↔ rank K f x < rank K f y := by
  refine ⟨h.less hx hy, fun lt => ?_⟩
  by_cases e : x = y
  · subst y; omega
  rcases h.total x hx y hy e with a | a
  · exact a
  · have := h.less hy hx a
    omega

/-- All strict total orders on the labelled input are realized by Valid. -/
theorem Strict.realize (h : Strict K f) (nd : K.Nodup) : Valid K (rank K f) := by
  refine fullMap _ _ _ (by simp) nd ?_ ?_
  · intro x hx
    have := properFilter (p := fun z => f z x) hx (h.irr x hx)
    apply List.mem_range'_1.mpr
    unfold rank
    omega
  · intro x hx y hy eq
    by_cases e : x = y
    · exact e
    rcases h.total x hx y hy e with lt | lt
    · have := h.less hx hy lt
      omega
    · have := h.less hy hx lt
      omega

theorem readsStrict (h : Valid K s) : Strict K (reads s) := by
  constructor
  · intro a _
    simp [reads]
  · intro a _ b _ c _ ha hb
    simp [reads] at ha hb ⊢
    omega
  · intro a ha b hb ne
    have := h.ne ha hb ne
    simp [reads]
    omega

theorem attained (hs : Valid K s) (lo : 1 ≤ r) (hi : r ≤ K.length) :
    ∃ x ∈ K, s x = r := by
  have hm : r ∈ List.range' 1 K.length := List.mem_range'_1.mpr (by omega)
  exact List.mem_map.mp (hs.mem_iff.mpr hm)

private theorem atLeastRank (hs : Valid K s) (ht : Valid K t)
    (lt : ∀ i ∈ K, ∀ j ∈ K, s i < s j → t i < t j) :
    ∀ a, ∀ j ∈ K, s j = a → a ≤ t j := by
  intro a
  induction a with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ a ih =>
    intro j hj he
    have h := hs.bound hj
    have g := ht.bound hj
    by_cases z : a = 0
    · omega
    obtain ⟨i,hi,ei⟩ := attained (r := a) hs (by omega) (by omega)
    have := ih i hi ei
    have := lt i hi j hj (by omega)
    omega

theorem sameRanks (hs : Valid K s) (ht : Valid K t)
    (h : ∀ i ∈ K, ∀ j ∈ K, (s i < s j ↔ t i < t j)) (hx : x ∈ K) : s x = t x :=
  Nat.le_antisymm (atLeastRank hs ht (fun i hi j hj => (h i hi j hj).mp) _ _ hx rfl)
    (atLeastRank ht hs (fun i hi j hj => (h i hi j hj).mpr) _ _ hx rfl)

theorem onePlusSmaller (hs : Valid K s) (nd : K.Nodup) (hx : x ∈ K) :
    s x = (K.filter (fun y => decide (s y < s x))).length + 1 := by
  have h := readsStrict hs
  refine sameRanks hs (h.realize nd) ?_ hx
  intro i hi j hj
  simpa only [reads, decide_eq_true_eq] using h.rankOrder hi hj

/-- Compare every unordered pair. This coarse bound witnesses nonvacuity. -/
abbrev Questions := List (Key × Key)

def pairs : List Key → Questions
  | [] => []
  | a :: K => K.map (fun b => (a,b)) ++ pairs K

theorem pairsIn (K : List Key) : ∀ p ∈ pairs K, p.1 ∈ K ∧ p.2 ∈ K := by
  induction K with
  | nil => simp [pairs]
  | cons a K ih =>
    intro p hp
    rcases List.mem_append.mp hp with g | g
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp g
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih p g).1,List.mem_cons_of_mem _ (ih p g).2⟩

theorem covers (hi : i ∈ K) (hj : j ∈ K) (ne : i ≠ j) :
    (i,j) ∈ pairs K ∨ (j,i) ∈ pairs K := by
  induction K with
  | nil => simp at hi
  | cons a K ih =>
    rcases List.mem_cons.mp hi with rfl | hi'
    · left
      exact List.mem_append_left _ (List.mem_map_of_mem ((List.mem_cons.mp hj).resolve_left
        (Ne.symm ne)))
    rcases List.mem_cons.mp hj with rfl | hj
    · right
      exact List.mem_append_left _ (List.mem_map_of_mem hi')
    exact (ih hi' hj).imp (List.mem_append_right _) (List.mem_append_right _)

def Agree (qs : Questions) (s t : Order) : Prop :=
  ∀ p ∈ qs, (s p.1 < s p.2 ↔ t p.1 < t p.2)

theorem sameAnswers (hs : Valid K s) (ht : Valid K t) (h : Agree (pairs K) s t)
    (i : Key) (hi : i ∈ K) (j : Key) (hj : j ∈ K) : s i < s j ↔ t i < t j := by
  by_cases ne : i = j
  · subst i; simp
  rcases covers hi hj ne with p | p
  · exact h _ p
  · have hh : s j < s i ↔ t j < t i := h _ p
    have := hs.ne hi hj ne
    have := ht.ne hi hj ne
    omega

theorem askAll (qs : Questions) (P : Info) (lo : 1 ≤ r) (hi : r ≤ K.length)
    (inside : ∀ p ∈ qs, p.1 ∈ K ∧ p.2 ∈ K)
    (finish : ∀ s t, Valid K s → Valid K t → P s → P t → Agree qs s t →
      ∀ a ∈ K, s a = t a) : Can K r P qs.length := by
  induction qs generalizing P with
  | nil =>
    by_cases any : ∃ s, Valid K s ∧ P s
    · obtain ⟨s,hs,hp⟩ := any
      obtain ⟨a,ha,e⟩ := attained hs lo hi
      exact .done a fun t ht hq =>
        ⟨ha,(finish t s ht hs hq hp (by simp [Agree]) a ha).trans e⟩
    · exact .done 0 fun t ht hq => False.elim (any ⟨t,ht,hq⟩)
  | cons p qs ih =>
    obtain ⟨ha,hb⟩ := inside p List.mem_cons_self
    have g := fun a (h : a ∈ qs) => inside a (List.mem_cons_of_mem _ h)
    refine .ask p.1 p.2 ha hb (ih _ g ?_) (ih _ g ?_)
    all_goals
      intro s t hs ht hp hq he
      apply finish s t hs ht hp.1 hq.1
      intro a ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · have := hp.2
        have := hq.2
        omega
      · exact he a ha'

theorem bruteUpper (lo : 1 ≤ r) (hi : r ≤ n) :
    Achieves n r (pairs (List.range n)).length := by
  apply upper_iff.mp
  apply askAll _ _ lo (by simpa using hi) (pairsIn _)
  exact fun _ _ hs ht _ _ h _ hx => sameRanks hs ht (sameAnswers hs ht h) hx

theorem nonvacuity (lo : 1 ≤ r) (hi : r ≤ n) :
    (∃ s, Valid (List.range n) s) ∧ (∃ w, Solves n r w) ∧ (∃ m, Correct n r m) := by
  have h := bruteUpper lo hi
  obtain ⟨m,hm⟩ := bounded_iff.mpr h
  obtain ⟨w,hw,_⟩ := h
  refine ⟨⟨_,descValid List.nodup_range⟩,⟨w,hw⟩,m,fun s hs => ?_⟩
  obtain ⟨a,c,g,ha,e,_⟩ := hm s hs
  exact ⟨a,c,g,ha,e⟩

theorem control17 : AtMost 17 6 136 ∧ AtMost 17 9 136 ∧
    ¬ Needs 17 6 137 ∧ ¬ Needs 17 9 137 := by
  have s : Achieves 17 6 136 := bruteUpper (by decide) (by decide)
  have t : Achieves 17 9 136 := bruteUpper (by decide) (by decide)
  exact ⟨bounded_iff.mpr s,bounded_iff.mpr t,fun h => incompatible h (by decide) s,
    fun h => incompatible h (by decide) t⟩

end Audit

namespace Audit
open Selection
variable {n r b d : Nat} {m : Machine} {s : Order}

/-- A maximum has an attaining order. Its comparison count bounds every run. -/
def Peak (n : Nat) (m : Machine) (c : Nat) : Prop :=
  (∃ s, Valid (List.range n) s ∧ ∃ x, Run n m s m.start x c) ∧
  ∀ s, Valid (List.range n) s → ∀ x d, Run n m s m.start x d → d ≤ c

private def PeakOn (n : Nat) (m : Machine) (P : Info) (c : Nat) : Prop :=
  (∃ s, Valid (List.range n) s ∧ P s ∧ ∃ x, Run n m s m.start x c) ∧
  ∀ s, Valid (List.range n) s → P s → ∀ x d, Run n m s m.start x d → d ≤ c

private theorem peakSplit (P A B : Info) (split : ∀ t, P t ↔ A t ∨ B t)
    (someP : ∃ t, Valid (List.range n) t ∧ P t)
    (left : (∃ t, Valid (List.range n) t ∧ A t) → ∃ d, PeakOn n m A d)
    (right : (∃ t, Valid (List.range n) t ∧ B t) → ∃ d, PeakOn n m B d) :
    ∃ d, PeakOn n m P d := by
  by_cases a : ∃ t, Valid (List.range n) t ∧ A t
  · obtain ⟨i,⟨s,hs,ha,u⟩,le⟩ := left a
    by_cases b : ∃ t, Valid (List.range n) t ∧ B t
    · obtain ⟨j,⟨t,ht,hb,v⟩,le'⟩ := right b
      refine ⟨max i j,?_,?_⟩
      · rcases Nat.le_total i j with h | h
        · rw [Nat.max_eq_right h]
          exact ⟨t,ht,(split t).mpr (.inr hb),v⟩
        · rw [Nat.max_eq_left h]
          exact ⟨s,hs,(split s).mpr (.inl ha),u⟩
      · intro w hw hp x d run
        rcases (split w).mp hp with h | h
        · exact Nat.le_trans (le w hw h x d run) (Nat.le_max_left _ _)
        · exact Nat.le_trans (le' w hw h x d run) (Nat.le_max_right _ _)
    · refine ⟨i,⟨s,hs,(split s).mpr (.inl ha),u⟩,fun w hw hp =>
        le w hw (((split w).mp hp).resolve_right (fun h => b ⟨w,hw,h⟩))⟩
  · obtain ⟨w,hw,hp⟩ := someP
    obtain ⟨j,⟨t,ht,hb,v⟩,le⟩ :=
      right ⟨w,hw,((split w).mp hp).resolve_left (fun h => a ⟨w,hw,h⟩)⟩
    exact ⟨j,⟨t,ht,(split t).mpr (.inr hb),v⟩,fun z hz h =>
      le z hz (((split z).mp h).resolve_left (fun k => a ⟨z,hz,k⟩))⟩

private theorem peakAux (hm : Correct n r m) (qs : Questions) (P : Info)
    (someP : ∃ t, Valid (List.range n) t ∧ P t)
    (cover : ∀ s t, P s → P t → Agree qs s t → Agree (pairs (List.range n)) s t) :
    ∃ c, PeakOn n m P c := by
  induction qs generalizing P with
  | nil =>
    obtain ⟨s,hs,hp⟩ := someP
    obtain ⟨x,c,a,_⟩ := hm s hs
    refine ⟨c,⟨s,hs,hp,x,a⟩,?_⟩
    intro t ht hq y d run
    have same := sameAnswers hs ht (cover s t hp hq (by simp [Agree]))
    have atT := a.onOrder (t := t) (fun i hi j hj =>
      same i (List.mem_range.mpr hi) j (List.mem_range.mpr hj))
    exact Nat.le_of_eq (run.deterministic atT).2
  | cons p qs ih =>
    refine peakSplit P (fun t => P t ∧ t p.1 < t p.2)
      (fun t => P t ∧ ¬ t p.1 < t p.2) (fun t => ?_) someP ?_ ?_
    · by_cases e : t p.1 < t p.2 <;> simp [e]
    all_goals
      intro existsP
      refine ih _ existsP ?_
      intro s t hp hq h
      apply cover s t hp.1 hq.1
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have := hp.2
        have := hq.2
        omega
      · exact h a ha

/-- Pointwise termination suffices, even if the state type is infinite. -/
theorem maximum (hm : Correct n r m) : ∃ c, Peak n m c := by
  obtain ⟨c,⟨s,hs,_,x,run⟩,le⟩ := peakAux hm (pairs (List.range n)) Free
    ⟨_,descValid List.nodup_range,trivial⟩ (fun _ _ _ _ h => h)
  exact ⟨c,⟨s,hs,x,run⟩,fun t ht => le t ht trivial⟩

def Optimum (n r b : Nat) : Prop :=
  (∃ m, Correct n r m ∧ Peak n m b) ∧ ∀ m, Correct n r m → ∀ d, Peak n m d → b ≤ d

theorem optimum_iff : Optimum n r b ↔ Needs n r b ∧ Achieves n r b := by
  constructor
  · rintro ⟨⟨m,hm,_,le⟩,lower⟩
    refine ⟨hard_iff.mp ?_,bounded_iff.mp ?_⟩
    · intro w hw
      obtain ⟨d,h⟩ := maximum hw
      obtain ⟨t,ht,x,u⟩ := h.1
      exact ⟨t,ht,x,d,u,lower _ hw _ h⟩
    · refine ⟨m,fun s hs => ?_⟩
      obtain ⟨x,c,g,hx,he⟩ := hm s hs
      exact ⟨x,c,g,hx,he,le s hs x c g⟩
  · rintro ⟨hl,hu⟩
    have lower : ∀ m, Correct n r m → ∀ d, Peak n m d → b ≤ d := by
      intro w hw d peak
      obtain ⟨s,hs,x,c,run,hb⟩ := hard_iff.mpr hl w hw
      exact Nat.le_trans hb (peak.2 s hs x c run)
    obtain ⟨m,hm⟩ := bounded_iff.mpr hu
    have ok : Correct n r m := by
      intro s hs
      obtain ⟨x,c,a,hx,e,_⟩ := hm s hs
      exact ⟨x,c,a,hx,e⟩
    obtain ⟨d,h⟩ := maximum ok
    obtain ⟨s,hs,x,run⟩ := h.1
    obtain ⟨_,c,g,_,_,le⟩ := hm s hs
    have eq := (run.deterministic g).2
    have := lower m ok d h
    have e : d = b := by omega
    exact ⟨⟨m,ok,e ▸ h⟩,lower⟩

/-- There really is a least achievable peak at every admissible rank. -/
theorem hasOptimum (lo : 1 ≤ r) (hi : r ≤ n) : ∃ c, Optimum n r c := by
  suffices ∀ b, Achieves n r b → ∃ c, Optimum n r c from this _ (bruteUpper lo hi)
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro h
    by_cases lower : Needs n r b
    · exact ⟨b,optimum_iff.mpr ⟨lower,h⟩⟩
    apply Classical.byContradiction
    intro none
    apply lower
    intro w hw
    by_cases e : b = 0
    · exact ⟨_,descValid List.nodup_range,e ▸ Nat.zero_le _⟩
    apply Classical.byContradiction
    intro small
    refine none (ih (b-1) (by omega) ⟨w,hw,?_⟩)
    intro s hs
    have hlt : ¬ b ≤ w.cost s := fun ge => small ⟨s,hs,ge⟩
    omega

/-- Exercise 26(b) when both relevant smaller bounds use the same threshold.
The third requirement follows by a single transfer. -/
theorem step3 (hn : 5 ≤ n) (hr : 2 ≤ r) (ht : r + 2 ≤ n)
    (a : Needs (n-1) (r-1) b) (c : Needs (n-2) r b) : Needs n r (b+3) := by
  have v : Lower (n-2+1) r (b+1) :=
    keepRank (n := n-2) (r := r) (by omega) (by omega) (lower_iff.mpr c)
  rw [show n - 2 + 1 = n - 1 by omega] at v
  have w : Lower n r (min (2+(b+1)) (min (3+b) (3+b))) :=
    exercise26b hn hr ht v (lower_iff.mpr a) (lower_iff.mpr c)
  exact lower_iff.mp (w.weaken (by omega))

theorem lower6 (p : Needs 14 5 23) (q : Needs 15 4 23) (u : Needs 15 6 26) :
    Needs 17 6 29 := by
  have v : Needs 16 5 26 := step3 (n := 16) (r := 5) (b := 23)
    (by decide) (by decide) (by decide) q p
  exact step3 (n := 17) (r := 6) (b := 26) (by decide) (by decide) (by decide) v u

theorem exact6 (p : AtLeast 14 5 23) (q : AtLeast 15 4 23) (u : AtLeast 15 6 26)
    (graph : AtMost 17 6 29) : Optimum 17 6 29 ∧ ¬ AtMost 17 6 28 := by
  have h := lower6 (hard_iff.mp p) (hard_iff.mp q) (hard_iff.mp u)
  exact ⟨optimum_iff.mpr ⟨h,bounded_iff.mp graph⟩,
    fun bad => incompatible h (by decide) (bounded_iff.mp bad)⟩

theorem median9 (p : AtLeast 15 8 27) (u : AtMost 17 9 31) :
    (Optimum 17 9 30 ∨ Optimum 17 9 31) ∧ ¬ AtMost 17 9 29 := by
  have h : Needs 17 9 30 := plusThree (by decide) (by decide) (hard_iff.mp p)
  obtain ⟨d,hd⟩ := hasOptimum (r := 9) (n := 17) (by decide) (by decide)
  obtain ⟨hl,hu⟩ := optimum_iff.mp hd
  have lo : ¬ d < 30 := fun le => incompatible h le hu
  have hi : ¬ 31 < d := fun le => incompatible hl le (bounded_iff.mp u)
  refine ⟨?_,fun bad => incompatible h (by decide) (bounded_iff.mp bad)⟩
  rcases (by omega : d = 30 ∨ d = 31) with e | e
  · exact .inl (e ▸ hd)
  · exact .inr (e ▸ hd)

/-- A correct solver cannot give two different ranks on the same input. -/
theorem distinctTargets (w : Tree) (six : Solves 17 6 w) : ¬ Solves 17 9 w := by
  intro nine
  have h : Valid (List.range 17) (descending (List.range 17)) := descValid List.nodup_range
  have a := (six.2 _ h).2
  have b := (nine.2 _ h).2
  omega

theorem invalidRank (w : Tree) (h : Solves n r w) : 1 ≤ r ∧ r ≤ n := by
  have val : Valid (List.range n) (descending (List.range n)) := descValid List.nodup_range
  obtain ⟨hm,e⟩ := h.2 _ val
  simpa only [e,List.length_range] using val.bound hm

#check @bounded_iff
#check @hard_iff
#check @Strict.realize
#check @onePlusSmaller
#check @nonvacuity
#check control17
#check @maximum
#check @hasOptimum
#check @optimum_iff
#check @step3
#check lower6
#check exact6
#check median9
#print axioms Run.deterministic
#print axioms Run.onOrder
#print axioms Run.realized
#print axioms strictify
#print axioms bounded_iff
#print axioms hard_iff
#print axioms Strict.realize
#print axioms Strict.rankOrder
#print axioms readsStrict
#print axioms onePlusSmaller
#print axioms bruteUpper
#print axioms nonvacuity
#print axioms control17
#print axioms maximum
#print axioms optimum_iff
#print axioms hasOptimum
#print axioms step3
#print axioms lower6
#print axioms exact6
#print axioms median9
#print axioms distinctTargets
#print axioms invalidRank

end Audit
