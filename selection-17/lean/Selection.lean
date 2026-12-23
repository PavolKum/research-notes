import Std

/-!
Adaptive order-statistic selection, using Lean 4.24 and Std.
Ranks are one-based from the smallest. Labels are arbitrary natural numbers.
See the last section for the precise hypotheses imported from the literature.
-/

set_option autoImplicit false
namespace Selection

abbrev Key := Nat
abbrev Order := Key → Nat
abbrev Info := Order → Prop

def Valid (K : List Key) (s : Order) : Prop :=
  (K.map s).Perm (List.range' 1 K.length)

def Free : Info := fun _ => True

variable {K J : List Key} {s : Order} {x y z n r d : Nat} {P Q : Info}

theorem Valid.reorder (h : Valid K s) (p : K.Perm J) : Valid J s := by
  unfold Valid at *
  rw [← p.length_eq]
  exact (p.symm.map s).trans h

theorem Valid.bound (h : Valid K s) (hx : x ∈ K) : 1 ≤ s x ∧ s x ≤ K.length := by
  have hm := List.Perm.mem_iff h |>.mp (List.mem_map_of_mem (f := s) hx)
  obtain ⟨i, hi, he⟩ := List.mem_range'.mp hm
  omega

private theorem injOfMap (h : (K.map s).Nodup) (hx : x ∈ K) (hy : y ∈ K)
    (e : s x = s y) : x = y := by
  induction K with
  | nil => simp at hx
  | cons a K ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx <;>
      rcases List.mem_cons.mp hy with hya | hy
    · exact hya.symm
    · exact False.elim (h.1 (e.symm ▸ List.mem_map_of_mem (f := s) hy))
    · subst y
      exact False.elim (h.1 (e ▸ List.mem_map_of_mem (f := s) hx))
    · exact ih h.2 hx hy

theorem Valid.ne (h : Valid K s) (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    s x ≠ s y :=
  fun e => hne (injOfMap (List.Perm.nodup (List.Perm.symm h) (List.nodup_range' 1)) hx hy e)

/-- A finite binary decision tree whose longest path uses at most d comparisons.
The two premises of 'ask' allow independent adaptive choices. An unreachable
leaf may return any label. Only labels in K can be compared. -/
inductive Can (K : List Key) (r : Nat) : Info → Nat → Prop
  | done {P : Info} {d : Nat} (x : Key)
      (correct : ∀ s, Valid K s → P s → x ∈ K ∧ s x = r) : Can K r P d
  | ask {P : Info} {d : Nat} (x y : Key) (hx : x ∈ K) (hy : y ∈ K)
      (yes : Can K r (fun s => P s ∧ s x < s y) d)
      (no : Can K r (fun s => P s ∧ ¬ s x < s y) d) : Can K r P (d+1)

/-- A lower bound applies to every labelling of the n input positions. -/
def Lower (n r b : Nat) : Prop :=
  ∀ {K : List Key} {d : Nat}, K.Nodup → K.length = n → Can K r Free d → b ≤ d

def Upper (n r b : Nat) : Prop := Can (List.range n) r Free b

def Exact (n r b : Nat) : Prop := Lower n r b ∧ Upper n r b

theorem Can.restrict (h : Can K r P d) (p : K.Perm J)
    (hp : ∀ s, Valid J s → Q s → P s) : Can J r Q d := by
  induction h generalizing Q with
  | done a hc =>
    refine .done a fun s hs hq => ?_
    have t := hc s (hs.reorder p.symm) (hp s hs hq)
    exact ⟨p.mem_iff.mp t.1, t.2⟩
  | ask a b ha hb _ _ il ir =>
    exact .ask a b (p.mem_iff.mp ha) (p.mem_iff.mp hb)
      (il fun s hs hq => ⟨hp s hs hq.1, hq.2⟩)
      (ir fun s hs hq => ⟨hp s hs hq.1, hq.2⟩)

/-- Relabel the keys throughout a tree, also allowing a stronger promise. -/
theorem Can.rename (h : Can K r P d) (f : Key → Key) (p : (K.map f).Perm J)
    (hp : ∀ s, Valid J s → Q s → P (s ∘ f)) : Can J r Q d := by
  have mem : ∀ a ∈ K, f a ∈ J := fun _ ha =>
    p.mem_iff.mp (List.mem_map_of_mem ha)
  have val : ∀ s, Valid J s → Valid K (s ∘ f) := by
    intro s hs
    have hh := hs.reorder p.symm
    simpa only [Valid, List.map_map, List.length_map] using hh
  induction h generalizing Q with
  | done a hc =>
    refine .done (f a) fun s hs hq => ?_
    have t := hc (s ∘ f) (val s hs) (hp s hs hq)
    exact ⟨mem a t.1, t.2⟩
  | ask a b ha hb _ _ il ir =>
    exact .ask (f a) (f b) (mem a ha) (mem b hb)
      (il fun s hs hq => ⟨hp s hs hq.1, hq.2⟩)
      (ir fun s hs hq => ⟨hp s hs hq.1, hq.2⟩)

/-- The two strict branches at a comparison of distinct keys. -/
def Split (K : List Key) (r : Nat) (P : Info) (d x y : Nat) : Prop :=
  Can K r (fun s => P s ∧ s x < s y) d ∧ Can K r (fun s => P s ∧ s y < s x) d

theorem Split.flip (h : Split K r P d x y) : Split K r P d y x := h.symm

theorem Split.move (h : Split K r P d x y) (p : K.Perm J)
    (hp : ∀ s, Q s → P s) : Split J r Q d x y :=
  ⟨h.1.restrict p (fun s _ hq => ⟨hp s hq.1, hq.2⟩),
   h.2.restrict p (fun s _ hq => ⟨hp s hq.1, hq.2⟩)⟩

theorem splitOfAsk
    (hl : Can K r (fun s => P s ∧ s x < s y) d)
    (hr : Can K r (fun s => P s ∧ ¬ s x < s y) d) : Split K r P d x y := by
  exact ⟨hl, hr.restrict (.refl _) fun _ _ h => ⟨h.1, Nat.not_lt_of_ge (Nat.le_of_lt h.2)⟩⟩

-- End of the comparison model.

/-! Removing an extreme key. The smaller problem has rank r. -/

def bump (lo : Bool) : Nat := if lo then 1 else 0

def insertEnd (lo : Bool) (z : Key) (K : List Key) (s : Order) : Order :=
  fun x => if x = z then (if lo then 1 else K.length + 1) else s x + bump lo

variable {lo : Bool}

@[simp] theorem insert_self :
    insertEnd lo z K s z = (if lo then 1 else K.length + 1) := by
  simp [insertEnd]

theorem insert_other (hx : x ≠ z) : insertEnd lo z K s x = s x + bump lo := by
  simp [insertEnd, hx]

theorem insert_mem (hz : z ∉ K) (hx : x ∈ K) :
    insertEnd lo z K s x = s x + bump lo :=
  insert_other (fun e => hz (e ▸ hx))

theorem Valid.insert (h : Valid K s) (hz : z ∉ K) (lo : Bool) :
    Valid (z :: K) (insertEnd lo z K s) := by
  have he : K.map (insertEnd lo z K s) = (K.map s).map (fun i => bump lo + i) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => (insert_mem hz ha).trans (Nat.add_comm _ _)
  have hh := List.Perm.map (fun i => bump lo + i) h
  rw [List.map_add_range'] at hh
  unfold Valid
  rw [List.length_cons, List.map_cons, he, insert_self]
  cases lo with
  | true =>
    rw [List.range'_succ]
    exact .cons _ hh
  | false =>
    rw [List.range'_1_concat, Nat.add_comm 1]
    exact (hh.cons _).trans (List.perm_append_comm (l₁ := [_]) (l₂ := _))

theorem Valid.atMin (h : Valid K s) (hz : z ∉ K) (hx : x ∈ K) :
    insertEnd true z K s z < insertEnd true z K s x := by
  rw [insert_self, insert_mem hz hx]
  simpa [bump] using (h.bound hx).1

theorem Valid.atMax (h : Valid K s) (hz : z ∉ K) (hx : x ∈ K) :
    insertEnd false z K s x < insertEnd false z K s z := by
  rw [insert_self, insert_mem hz hx]
  simpa [bump] using Nat.lt_succ_of_le (h.bound hx).2

theorem Can.more (h : Can K r P d) : Can K r P (d+1) := by
  induction h with
  | done a hc => exact .done a hc
  | ask a b ha hb _ _ il ir => exact .ask a b ha hb il ir

/-- Run the tree after placing a fixed key last (lo=false) or first (lo=true).
Queries involving that key become constants. All other queries are retained. -/
theorem Can.pin (h : Can (z :: K) (r + bump lo) P d)
    (hz : z ∉ K) (hr : 1 ≤ r) (hr' : r ≤ K.length)
    (hp : ∀ s, Valid K s → Q s → P (insertEnd lo z K s)) : Can K r Q d := by
  induction h generalizing Q with
  | done a hc =>
    refine .done a fun s hs hq => ?_
    obtain ⟨ha, he⟩ := hc _ (hs.insert hz lo) (hp s hs hq)
    rcases List.mem_cons.mp ha with e | ha
    · subst a
      rw [insert_self] at he
      cases lo <;> simp [bump] at he <;> omega
    · rw [insert_mem hz ha] at he
      exact ⟨ha, Nat.add_right_cancel he⟩
  | ask a b ha hb _ _ il ir =>
    rcases List.mem_cons.mp ha with e | ha <;>
      rcases List.mem_cons.mp hb with f | hb
    · subst a b
      exact ir (fun s hs hq => ⟨hp s hs hq, Nat.lt_irrefl _⟩) |>.more
    · subst a
      cases lo with
      | false => exact (ir fun s hs hq =>
          ⟨hp s hs hq, Nat.not_lt_of_ge (Nat.le_of_lt (hs.atMax hz hb))⟩).more
      | true => exact (il fun s hs hq => ⟨hp s hs hq, hs.atMin hz hb⟩).more
    · subst b
      cases lo with
      | false => exact (il fun s hs hq => ⟨hp s hs hq, hs.atMax hz ha⟩).more
      | true => exact (ir fun s hs hq =>
          ⟨hp s hs hq, Nat.not_lt_of_ge (Nat.le_of_lt (hs.atMin hz ha))⟩).more
    · refine .ask a b ha hb (il ?_) (ir ?_)
      · intro s hs hq
        refine ⟨hp s hs hq.1, ?_⟩
        rw [insert_mem hz ha, insert_mem hz hb]
        exact Nat.add_lt_add_right hq.2 _
      · intro s hs hq
        refine ⟨hp s hs hq.1, ?_⟩
        rw [insert_mem hz ha, insert_mem hz hb]
        exact fun e => hq.2 (Nat.lt_of_add_lt_add_right e)

-- End of the simulation.

/-! Disjoint components. Orient every displayed list from larger to smaller,
mirroring the exercise so that ranks can be counted directly from the bottom. -/

inductive Block
  | one (a : Key)
  | pair (b c : Key)          -- b > c
  | fork (u v e : Key)        -- u,v > e
  | four (f g i h : Key)      -- f > g > h, i > h

open Block

def Block.keys : Block → List Key
  | one a => [a]
  | pair b c => [b,c]
  | fork u v e => [u,v,e]
  | four f g i h => [f,g,i,h]

def Block.ok : Block → Info
  | one _ => Free
  | pair b c => fun s => s c < s b
  | fork u v e => fun s => s e < s u ∧ s e < s v
  | four f g i h => fun s => s g < s f ∧ s h < s g ∧ s h < s i

abbrev Forest := List Block

def keys (L : Forest) : List Key := L.flatMap Block.keys

def paid : Forest → Nat
  | [] => 0
  | b :: L => b.keys.length - 1 + paid L

def fits (L : Forest) : Info := fun s => ∀ b ∈ L, b.ok s

/-- In narrow mode only singles and pairs are allowed. -/
def Allowed (wide : Bool) (L : Forest) : Prop :=
  ∀ b ∈ L, b.keys.length ≤ (if wide then 4 else 2)

variable {a b : Block} {L R : Forest} {wide : Bool}

@[simp] theorem keys_cons : keys (b :: L) = b.keys ++ keys L := rfl
@[simp] theorem keys_append : keys (L ++ R) = keys L ++ keys R :=
  List.flatMap_append
@[simp] theorem fits_cons : fits (b :: L) s ↔ b.ok s ∧ fits L s := by
  simp [fits]
@[simp] theorem fits_append : fits (L ++ R) s ↔ fits L s ∧ fits R s := by
  simp [fits, or_imp, forall_and]
@[simp] theorem allow_cons : Allowed wide (b :: L) ↔
    b.keys.length ≤ (if wide then 4 else 2) ∧ Allowed wide L := by
  simp [Allowed]

theorem permKeys (h : L.Perm R) : (keys L).Perm (keys R) := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact ih.append_left a.keys
  | swap a b t =>
    simpa only [keys_cons, List.append_assoc] using
      (List.perm_append_comm (l₁ := b.keys) (l₂ := a.keys)).append_right (keys t)
  | trans _ _ ih ih' => exact ih.trans ih'

theorem permPaid (h : L.Perm R) : paid L = paid R := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [paid, ih]
  | swap a b t => simp only [paid]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem permFits (h : L.Perm R) (hs : fits L s) : fits R s :=
  fun a ha => hs a (h.mem_iff.mpr ha)

theorem permAllow (h : L.Perm R) (ha : Allowed wide L) : Allowed wide R :=
  fun a h' => ha a (h.mem_iff.mpr h')

theorem focus (hx : x ∈ keys L) :
    ∃ b R, L.Perm (b :: R) ∧ x ∈ b.keys := by
  obtain ⟨b, hb, hxB⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hb
  exact ⟨b, l ++ r, List.perm_middle, hxB⟩

theorem Block.transfer {t : Order} (h : b.ok s)
    (lt : ∀ i ∈ b.keys, ∀ j ∈ b.keys, s i < s j → t i < t j) : b.ok t := by
  cases b with
  | one => trivial
  | pair => exact lt _ (by simp [Block.keys]) _ (by simp [Block.keys]) h
  | fork => exact ⟨lt _ (by simp [Block.keys]) _ (by simp [Block.keys]) h.1,
                    lt _ (by simp [Block.keys]) _ (by simp [Block.keys]) h.2⟩
  | four => exact ⟨lt _ (by simp [Block.keys]) _ (by simp [Block.keys]) h.1,
                    lt _ (by simp [Block.keys]) _ (by simp [Block.keys]) h.2.1,
                    lt _ (by simp [Block.keys]) _ (by simp [Block.keys]) h.2.2⟩

theorem fits.shift {t : Order} (h : fits L s) (k : Nat)
    (eq : ∀ i ∈ keys L, t i = s i + k) : fits L t := by
  intro b hb
  refine Block.transfer (h b hb) ?_
  intro i hi j hj hlt
  rw [eq i (List.mem_flatMap.mpr ⟨b, hb, hi⟩), eq j (List.mem_flatMap.mpr ⟨b, hb, hj⟩)]
  exact Nat.add_lt_add_right hlt _

/-! Each forest has a linear extension. Moving a block with the proposed
output from the beginning to the end changes that output's rank. -/

def descending : List Key → Order
  | [] => fun _ => 0
  | z :: K => insertEnd false z K (descending K)

theorem descValid (h : K.Nodup) : Valid K (descending K) := by
  induction K with
  | nil => exact .refl _
  | cons z K ih =>
    obtain ⟨hz, hk⟩ := List.nodup_cons.mp h
    exact (ih hk).insert hz false

theorem descLeft (J : List Key) (hx : x ∈ K) :
    descending (K ++ J) x = descending K x + J.length := by
  induction K with
  | nil => simp at hx
  | cons z K ih =>
    by_cases e : x = z
    · subst x
      simp only [List.cons_append, descending, insert_self, List.length_append, Bool.false_eq_true,
        if_false]
      omega
    · simp only [List.cons_append, descending, insert_other e, bump, Bool.false_eq_true,
        if_false, Nat.add_zero]
      exact ih ((List.mem_cons.mp hx).resolve_left e)

theorem descRight (J : List Key) (hx : x ∉ K) :
    descending (K ++ J) x = descending J x := by
  induction K with
  | nil => rfl
  | cons z K ih =>
    simp only [List.mem_cons, not_or] at hx
    simpa [descending, insert_other hx.1, bump] using ih hx.2

theorem descBlock (h : b.keys.Nodup) : b.ok (descending b.keys) := by
  cases b <;> simp [Block.keys, List.nodup_cons] at h <;>
    simp_all [Block.ok, Block.keys, Free, descending, insertEnd, bump, Ne.symm]

theorem descFits (h : (keys L).Nodup) : fits L (descending (keys L)) := by
  induction L with
  | nil => simp [fits]
  | cons b L ih =>
    rw [keys_cons, List.nodup_append] at h
    rw [fits_cons, keys_cons]
    refine ⟨Block.transfer (descBlock h.1) ?_, (ih h.2.1).shift 0 ?_⟩
    · intro i hi j hj hlt
      rw [descLeft _ hi, descLeft _ hj]
      exact Nat.add_lt_add_right hlt _
    · intro i hi
      exact descRight _ (fun h' => h.2.2 i h' i hi rfl)

theorem noLeaf (hd : (keys L).Nodup) (ha : Allowed wide L)
    (big : (if wide then 4 else 2) < (keys L).length)
    (hc : ∀ s, Valid (keys L) s → fits L s → x ∈ keys L ∧ s x = r) : False := by
  obtain ⟨b, R, p, hm⟩ := focus (hc _ (descValid hd) (descFits hd)).1
  have eq : ∀ T, L.Perm T → descending (keys T) x = r := by
    intro T ht
    have nd := (permKeys ht).nodup hd
    exact (hc _ ((descValid nd).reorder (permKeys ht).symm) (permFits ht.symm (descFits nd))).2
  have e := eq _ p
  have e' := eq _ (p.trans (List.perm_append_comm (l₁ := [b]) (l₂ := R)))
  have nd := (permKeys p).nodup hd
  rw [keys_cons, List.nodup_append] at nd
  have hx : x ∉ keys R := fun h => nd.2.2 x hm x h rfl
  rw [keys_cons, descLeft _ hm] at e
  rw [keys_append, descRight _ hx] at e'
  have single : keys [b] = b.keys := by simp [keys]
  rw [single] at e'
  rw [(permKeys p).length_eq, keys_cons, List.length_append] at big
  have hb := (allow_cons.mp (permAllow p ha)).1
  omega

-- End of the no-leaf argument.

/-! Rebuilding a remaining forest starting with no information. It suffices
to force the specified inequalities. Extra comparisons implied along some
branches of a rebuilding tree need not be used by the continuation. -/

def exch (x y : Key) (z : Key) : Key :=
  if z = x then y else if z = y then x else z

theorem exchPerm (hd : K.Nodup) (hx : x ∈ K) (hy : y ∈ K) :
    (K.map (exch x y)).Perm K := by
  by_cases e : x = y
  · subst y
    have hh : exch x x = id := by
      funext a
      by_cases h : a = x <;> simp [exch, h]
    rw [hh, List.map_id]
  obtain ⟨l, u, rfl⟩ := List.append_of_mem hx
  have p := List.perm_middle (a := x) (l₁ := l) (l₂ := u)
  have hy' := (List.mem_cons.mp (p.mem_iff.mp hy)).resolve_left (Ne.symm e)
  obtain ⟨l', u', h'⟩ := List.append_of_mem hy'
  rw [h'] at p
  have q := p.trans (List.Perm.cons x List.perm_middle)
  have hh := q.nodup hd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hh
  have rest : (l' ++ u').map (exch x y) = (l' ++ u') := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro a ha
    have ha' : a ≠ x := fun he => hh.1.2 (he ▸ ha)
    have ha'' : a ≠ y := fun he => hh.2.1 (he ▸ ha)
    simp [exch, ha', ha'']
  refine (q.map _).trans (List.Perm.trans ?_ q.symm)
  simp only [List.map_cons, rest]
  have ey : exch x y y = x := by simp [exch, Ne.symm e]
  have ex : exch x y x = y := by simp [exch]
  rw [ex, ey]
  exact List.Perm.swap _ _ _

theorem fits.exchange (h : fits L s) (hx : x ∉ keys L) (hy : y ∉ keys L) :
    fits L (s ∘ exch x y) := by
  refine h.shift 0 ?_
  intro a ha
  have h1 : a ≠ x := fun he => hx (he ▸ ha)
  have h2 : a ≠ y := fun he => hy (he ▸ ha)
  simp [exch, h1, h2]

theorem Can.force (t : Can K r P d) (hdx : x ∈ K) (hdy : y ∈ K) (hne : x ≠ y)
    (f : Key → Key) (hf : (K.map f).Perm K)
    (hl : ∀ s, Q s → s x < s y → P s)
    (hr : ∀ s, Q s → s y < s x → P (s ∘ f)) : Can K r Q (d+1) := by
  refine .ask x y hdx hdy (t.restrict (.refl _) ?_) (t.rename f hf ?_)
  · exact fun s _ h => hl s h.1 h.2
  · intro s hs h
    have hne' := hs.ne hdx hdy hne
    exact hr s h.1 (by have := h.2; omega)

theorem chargePair {u v : Key} (hd : K.Nodup)
    (sub : ∀ a ∈ [u,v], a ∈ K) (dis : (u :: v :: keys L).Nodup)
    (t : Can K r (fits (pair u v :: L)) d) : Can K r (fits L) (d+1) := by
  have hu := sub u (by simp)
  have hv := sub v (by simp)
  simp only [List.nodup_cons, List.mem_cons, not_or] at dis
  refine t.force hv hu (Ne.symm dis.1.1) _ (exchPerm hd hu hv) ?_ ?_
  · exact fun _ h hlt => fits_cons.mpr ⟨hlt, h⟩
  · intro s h hlt
    refine fits_cons.mpr ⟨?_, h.exchange dis.1.2 dis.2.1⟩
    simpa [Block.ok, exch, Ne.symm dis.1.1] using hlt

theorem chargeBlock (hd : K.Nodup)
    (sub : ∀ a ∈ b.keys, a ∈ K) (dis : (keys (b :: L)).Nodup)
    (t : Can K r (fits (b :: L)) d) : Can K r (fits L) (d + (b.keys.length - 1)) := by
  cases b with
  | one a =>
    exact t.restrict (.refl _) (fun _ _ h => fits_cons.mpr ⟨trivial, h⟩)
  | pair u v => exact chargePair hd sub dis t
  | fork u v e =>
    -- Compare e,u first. If v then beats e for minimum, the chain
    -- u > e > v implies the required fork after exchanging e and v.
    have hv := sub v (by simp [Block.keys])
    have he := sub e (by simp [Block.keys])
    change (u :: v :: e :: keys L).Nodup at dis
    have dis' : (u :: e :: keys L).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at *
      exact ⟨dis.1.2, dis.2.2⟩
    refine chargePair (d := d+1) hd (fun a ha => sub a (by
      simp [Block.keys] at *; grind)) dis' ?_
    simp only [List.nodup_cons, List.mem_cons, not_or] at dis
    refine t.force he hv (Ne.symm dis.2.1.1) _ (exchPerm hd hv he) ?_ ?_
    · intro s h hlt
      obtain ⟨h1,h2⟩ := fits_cons.mp h
      exact fits_cons.mpr ⟨⟨h1,hlt⟩,h2⟩
    · intro s h hlt
      obtain ⟨h1,h2⟩ := fits_cons.mp h
      change s e < s u at h1
      refine fits_cons.mpr ⟨?_, h2.exchange dis.2.1.2 dis.2.2.1⟩
      simp [Block.ok, exch, Ne.symm dis.2.1.1, dis.1.1, dis.1.2.1]
      exact ⟨Nat.lt_trans hlt h1, hlt⟩
  | four f g i h =>
    -- Build two pairs, then compare their smaller endpoints. If the
    -- opposite pair wins for minimum, exchange the two pairs as units.
    have hf := sub f (by simp [Block.keys])
    have hg := sub g (by simp [Block.keys])
    have hi := sub i (by simp [Block.keys])
    have hh := sub h (by simp [Block.keys])
    have nd : (f :: g :: i :: h :: keys L).Nodup := dis
    refine chargePair (u := i) (v := h) (d := d+2) hd
      (fun a ha => sub a (by simp [Block.keys] at ha ⊢; grind))
      (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 ?_
    refine chargePair (u := f) (v := g) (d := d+1) hd
      (fun a ha => sub a (by simp [Block.keys] at ha ⊢; grind)) nd ?_
    have p : (K.map (exch f i ∘ exch g h)).Perm K := by
      rw [← List.map_map]
      exact ((exchPerm hd hg hh).map _).trans (exchPerm hd hf hi)
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    obtain ⟨⟨fg,fi,fh,fL⟩,⟨gi,gh,gL⟩,⟨ih,iL⟩,hL,_⟩ := nd
    refine t.force hh hg (Ne.symm gh) _ p ?_ ?_
    · intro s hw hlt
      obtain ⟨h1,h2⟩ := fits_cons.mp hw
      obtain ⟨h3,h4⟩ := fits_cons.mp h2
      exact fits_cons.mpr ⟨⟨h1,hlt,h3⟩,h4⟩
    · intro s hw hlt
      obtain ⟨h1,h2⟩ := fits_cons.mp hw
      obtain ⟨h3,h4⟩ := fits_cons.mp h2
      refine fits_cons.mpr ⟨?_, (h4.exchange fL iL).exchange gL hL⟩
      simp [Block.ok, exch, fg, fh, gi, ih, Ne.symm fg, Ne.symm fi,
        Ne.symm fh, Ne.symm gi, Ne.symm gh, Ne.symm ih]
      exact ⟨h3,hlt,h1⟩

theorem rebuildAux (hd : K.Nodup) (sub : ∀ a ∈ keys L, a ∈ K)
    (dis : (keys L).Nodup) (t : Can K r (fits L) d) : Can K r Free (d + paid L) := by
  induction L generalizing d with
  | nil => exact t.restrict (.refl _) (by simp [fits])
  | cons b L ih =>
    have t' := chargeBlock hd (fun a ha => sub a (List.mem_append_left _ ha)) dis t
    rw [keys_cons, List.nodup_append] at dis
    rw [paid, ← Nat.add_assoc]
    exact ih (fun a ha => sub a (List.mem_append_right _ ha)) dis.2.1 t'

theorem rebuild (hd : (keys L).Nodup) (t : Can (keys L) r (fits L) d) :
    Can (keys L) r Free (d + paid L) :=
  rebuildAux hd (fun _ ha => ha) hd t

-- End of the reconstruction bound.

/-! Generic exits. M is a proposed lower bound. After paying for the
remaining forest, the new budget is compared with a smaller-instance bound.
These are parameters to the induction, not postulated recurrence laws. -/

variable {M : Nat}

structure Goals (wide : Bool) (n r M : Nat) : Prop where
  big : (if wide then 4 else 2) < n
  lo : 2 ≤ r
  hi : r + (if wide then 2 else 1) ≤ n
  top : Lower (n-1) r (M-2)
  bot : Lower (n-1) (r-1) (M-(if wide then 3 else 2))
  both : wide = true → Lower (n-2) r (M-3)

structure Step (wide : Bool) (n r d : Nat) (L : Forest) (x y : Key) : Prop where
  nd : (keys L).Nodup
  size : (keys L).length = n
  good : Allowed wide L
  left : x ∈ keys L
  right : y ∈ keys L
  ne : x ≠ y
  sp : Split (keys L) r (fits L) d x y

theorem Step.flip (h : Step wide n r d L x y) : Step wide n r d L y x :=
  ⟨h.nd, h.size, h.good, h.right, h.left, Ne.symm h.ne, h.sp.flip⟩

theorem Step.move (h : Step wide n r d L x y) (p : L.Perm R) : Step wide n r d R x y :=
  ⟨(permKeys p).nodup h.nd, (permKeys p).length_eq.symm.trans h.size, permAllow p h.good,
   (permKeys p).mem_iff.mp h.left, (permKeys p).mem_iff.mp h.right, h.ne,
   h.sp.move (permKeys p) (fun _ => permFits p.symm)⟩

theorem fits.insert {J : List Key} (h : fits L s)
    (sub : ∀ a ∈ keys L, a ∈ J) (hz : z ∉ J) (lo : Bool) :
    fits L (insertEnd lo z J s) :=
  h.shift (bump lo) fun a ha => insert_mem hz (sub a ha)

theorem Step.top (q : Step wide n r d L x y) (G : Goals wide n r M)
    (R : Forest) (p : (keys L).Perm (x :: keys R)) (fee : paid R + 1 ≤ paid L)
    (cover : ∀ s, fits R s → (∀ a ∈ keys R, s a < s x) → fits L s) :
    M ≤ d + 1 + paid L := by
  obtain ⟨hx, hd⟩ := List.nodup_cons.mp (p.nodup q.nd)
  have size := p.length_eq
  rw [q.size, List.length_cons] at size
  have hy := (List.mem_cons.mp (p.mem_iff.mp q.right)).resolve_left (Ne.symm q.ne)
  have node := q.sp.2.restrict (Q := fun s => fits L s ∧ s y < s x) p (fun _ _ h => h)
  have t : Can (keys R) r (fits R) d := by
    refine Can.pin (lo := false) node hx (by have := G.lo; omega)
      (by have := G.hi; split at this <;> omega) ?_
    intro s hs h
    exact ⟨cover _ (h.insert (fun _ ha => ha) hx false) (fun _ ha => hs.atMax hx ha),
      hs.atMax hx hy⟩
  have := G.top hd (by omega) (rebuild hd t)
  omega

theorem Step.bot (q : Step wide n r d L x y) (G : Goals wide n r M)
    (R : Forest) (p : (keys L).Perm (x :: keys R))
    (fee : paid R + (if wide then 2 else 1) ≤ paid L)
    (cover : ∀ s, fits R s → (∀ a ∈ keys R, s x < s a) → fits L s) :
    M ≤ d + 1 + paid L := by
  obtain ⟨hx, hd⟩ := List.nodup_cons.mp (p.nodup q.nd)
  have size := p.length_eq
  rw [q.size, List.length_cons] at size
  have hy := (List.mem_cons.mp (p.mem_iff.mp q.right)).resolve_left (Ne.symm q.ne)
  have node := q.sp.1.restrict (Q := fun s => fits L s ∧ s x < s y) p (fun _ _ h => h)
  have hr := G.lo
  have e : r = (r - 1) + bump true := by simp [bump]; omega
  rw [e] at node
  have t : Can (keys R) (r-1) (fits R) d := by
    refine Can.pin node hx (by omega) (by have := G.hi; omega) ?_
    intro s hs h
    exact ⟨cover _ (h.insert (fun _ ha => ha) hx true) (fun _ ha => hs.atMin hx ha),
      hs.atMin hx hy⟩
  have := G.bot hd (by omega) (rebuild hd t)
  cases wide <;> simp at fee this <;> omega

/-- Pin z largest and the queried x second largest. The other endpoint
can be z itself. The direction of that comparison then reverses. -/
theorem Step.both (q : Step true n r d L x y) (G : Goals true n r M)
    (z : Key) (R : Forest) (p : (keys L).Perm (z :: x :: keys R))
    (fee : paid R + 2 ≤ paid L)
    (cover : ∀ s, fits R s → s x < s z → (∀ a ∈ keys R, s a < s x) → fits L s) :
    M ≤ d + 1 + paid L := by
  obtain ⟨hz, nd⟩ := List.nodup_cons.mp (p.nodup q.nd)
  obtain ⟨hx, hd⟩ := List.nodup_cons.mp nd
  have size := p.length_eq
  rw [q.size, List.length_cons, List.length_cons] at size
  have hr := G.lo
  have hi : r + 2 ≤ n := G.hi
  let B : Info := fun s => fits R s ∧ ∀ a ∈ keys R, s a < s x
  have rel : ∀ s, Valid (x :: keys R) s → B s →
      fits L (insertEnd false z (x :: keys R) s) ∧
      insertEnd false z (x :: keys R) s x < insertEnd false z (x :: keys R) s z ∧
      ∀ a ∈ keys R, insertEnd false z (x :: keys R) s a <
        insertEnd false z (x :: keys R) s x := by
    intro s hs h
    have e := hs.atMax hz (List.mem_cons_self (a := x) (l := keys R))
    have ea : ∀ a ∈ keys R, insertEnd false z (x :: keys R) s a <
        insertEnd false z (x :: keys R) s x := by
      intro a ha
      rw [insert_mem hz (List.mem_cons_of_mem _ ha), insert_mem hz List.mem_cons_self]
      exact Nat.add_lt_add_right (h.2 a ha) _
    exact ⟨cover _ (h.1.insert (fun _ ha => List.mem_cons_of_mem _ ha) hz false) e ea, e, ea⟩
  have t : Can (x :: keys R) r B d := by
    by_cases he : y = z
    · subst y
      have node := q.sp.1.restrict (Q := fun s => fits L s ∧ s x < s z) p (fun _ _ h => h)
      refine Can.pin (lo := false) node hz (by omega) (by simp; omega) ?_
      exact fun s hs h => ⟨(rel s hs h).1, (rel s hs h).2.1⟩
    · have hy := (List.mem_cons.mp
        ((List.mem_cons.mp (p.mem_iff.mp q.right)).resolve_left he)).resolve_left (Ne.symm q.ne)
      have node := q.sp.2.restrict (Q := fun s => fits L s ∧ s y < s x) p (fun _ _ h => h)
      refine Can.pin (lo := false) node hz (by omega) (by simp; omega) ?_
      exact fun s hs h => ⟨(rel s hs h).1, (rel s hs h).2.2 y hy⟩
  have t' : Can (keys R) r (fits R) d := by
    refine Can.pin (lo := false) t hx (by omega) (by omega) ?_
    exact fun s hs h =>
      ⟨h.insert (fun _ ha => ha) hx false, fun _ ha => hs.atMax hx ha⟩
  have := G.both rfl hd (by omega) (rebuild hd t')
  omega

-- End of the exit lemmas.

/-! Exhaustive endpoint analysis. A free endpoint can still merge with
another one. Every other endpoint triggers a reduction immediately. -/

inductive OpenEnd : Bool → Block → Key → Prop
  | single (wide : Bool) (x : Key) : OpenEnd wide (one x) x
  | small (u v : Key) : OpenEnd true (pair u v) v

theorem classify (G : Goals wide n r M) (q : Step wide n r d (b :: L) x y)
    (hx : x ∈ b.keys) : M ≤ d + 1 + paid (b :: L) ∨ OpenEnd wide b x := by
  cases b with
  | one a =>
    simp [Block.keys] at hx
    subst x
    exact .inr (.single _ _)
  | pair u v =>
    simp [Block.keys] at hx
    rcases hx with rfl | rfl
    · left
      apply q.top G (one v :: L) (.refl _) (by simp [paid, Block.keys]; omega)
      intro s h lt
      exact fits_cons.mpr ⟨lt v (by simp [Block.keys]), (fits_cons.mp h).2⟩
    · cases wide with
      | true => exact .inr (.small _ _)
      | false =>
        left
        apply q.bot G (one u :: L) (List.Perm.swap _ _ _) (by simp [paid, Block.keys]; omega)
        intro s h lt
        exact fits_cons.mpr ⟨lt u (by simp [Block.keys]), (fits_cons.mp h).2⟩
  | fork u v e =>
    left
    have hw := (allow_cons.mp q.good).1
    have hw' : wide = true := by cases wide <;> simp_all [Block.keys]
    subst wide
    simp [Block.keys] at hx
    rcases hx with rfl | rfl | rfl
    · apply q.top G (pair v e :: L) (.refl _) (by simp [paid, Block.keys]; omega)
      intro s h lt
      obtain ⟨he,hL⟩ := fits_cons.mp h
      exact fits_cons.mpr ⟨⟨lt e (by simp [Block.keys]), he⟩, hL⟩
    · apply q.top G (pair u e :: L) (List.Perm.swap _ _ _) (by simp [paid, Block.keys]; omega)
      intro s h lt
      obtain ⟨he,hL⟩ := fits_cons.mp h
      exact fits_cons.mpr ⟨⟨he, lt e (by simp [Block.keys])⟩, hL⟩
    · apply q.bot G (one u :: one v :: L)
        (List.perm_middle (l₁ := [u,v]) (l₂ := keys L)) (by simp [paid, Block.keys]; omega)
      intro s h lt
      exact fits_cons.mpr ⟨⟨lt u (by simp [Block.keys]), lt v (by simp [Block.keys])⟩,
        (fits_cons.mp (fits_cons.mp h).2).2⟩
  | four f g i h =>
    left
    have hw := (allow_cons.mp q.good).1
    have hw' : wide = true := by cases wide <;> simp_all [Block.keys]
    subst wide
    simp [Block.keys] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · apply q.top G (fork g i h :: L) (.refl _) (by simp [paid, Block.keys]; omega)
      intro s hR lt
      obtain ⟨he,hL⟩ := fits_cons.mp hR
      exact fits_cons.mpr ⟨⟨lt g (by simp [Block.keys]), he⟩,hL⟩
    · apply q.both G f (pair i h :: L) (.refl _) (by simp [paid, Block.keys]; omega)
      intro s hR gf lt
      obtain ⟨he,hL⟩ := fits_cons.mp hR
      exact fits_cons.mpr ⟨⟨gf, lt h (by simp [Block.keys]), he⟩,hL⟩
    · -- The i case. Remove f and i, leaving the pair g > h.
      -- Removing only i would leave a chain, outside our rebuild lemma.
      apply q.both G f (pair g h :: L) (.cons _ (List.Perm.swap _ _ _))
        (by simp [paid, Block.keys]; omega)
      intro s hR if' lt
      obtain ⟨he,hL⟩ := fits_cons.mp hR
      exact fits_cons.mpr ⟨⟨Nat.lt_trans (lt g (by simp [Block.keys])) if',
        he, lt h (by simp [Block.keys])⟩,hL⟩
    · apply q.bot G (pair f g :: one i :: L)
        (List.perm_middle (l₁ := [f,g,i]) (l₂ := keys L)) (by simp [paid, Block.keys]; omega)
      intro s hR lt
      obtain ⟨he,hL⟩ := fits_cons.mp hR
      exact fits_cons.mpr ⟨⟨he,lt g (by simp [Block.keys]),lt i (by simp [Block.keys])⟩,
        (fits_cons.mp hL).2⟩

-- End of the endpoint classification.

/-! The depth induction. One merge spends one comparison and increases
'paid' by one, so the lower bound is unchanged. -/

def Bound (wide : Bool) (n r M d : Nat) : Prop :=
  ∀ L : Forest, (keys L).Nodup → (keys L).length = n → Allowed wide L →
    Can (keys L) r (fits L) d → M ≤ d + paid L

theorem mergeSinglePair {u : Key} (ih : Bound true n r M d)
    (q : Step true n r d (one x :: pair u y :: L) x y) :
    M ≤ d + 1 + paid (one x :: pair u y :: L) := by
  have t : Can (keys (fork x u y :: L)) r (fits (fork x u y :: L)) d := by
    refine q.sp.2.restrict (.refl _) ?_
    intro s _ h
    obtain ⟨he,hL⟩ := fits_cons.mp h
    exact ⟨fits_cons.mpr ⟨trivial, fits_cons.mpr ⟨he.2,hL⟩⟩,he.1⟩
  have ha : Allowed true (fork x u y :: L) :=
    allow_cons.mpr ⟨by simp [Block.keys], (allow_cons.mp (allow_cons.mp q.good).2).2⟩
  have h := ih (fork x u y :: L) q.nd q.size ha t
  simp only [paid, Block.keys, List.length_cons, List.length_nil] at h ⊢
  omega

theorem merge (ih : Bound wide n r M d)
    (q : Step wide n r d (a :: b :: L) x y)
    (ha : OpenEnd wide a x) (hb : OpenEnd wide b y) :
    M ≤ d + 1 + paid (a :: b :: L) := by
  cases ha with
  | single =>
    cases hb with
    | single =>
      have t : Can (keys (pair x y :: L)) r (fits (pair x y :: L)) d := by
        refine q.sp.2.restrict (.refl _) ?_
        intro s _ h
        obtain ⟨he,hL⟩ := fits_cons.mp h
        exact ⟨fits_cons.mpr ⟨trivial, fits_cons.mpr ⟨trivial,hL⟩⟩,he⟩
      have ha' : Allowed wide (pair x y :: L) :=
        allow_cons.mpr ⟨by cases wide <;> simp [Block.keys],
          (allow_cons.mp (allow_cons.mp q.good).2).2⟩
      have h := ih (pair x y :: L) q.nd q.size ha' t
      simp only [paid, Block.keys, List.length_cons, List.length_nil] at h ⊢
      omega
    | small => exact mergeSinglePair ih q
  | small u =>
    cases hb with
    | single =>
      have p := List.Perm.swap (one y) (pair u x) L
      rw [permPaid p]
      exact mergeSinglePair ih (q.flip.move p)
    | small v =>
      have t : Can (keys (four u x v y :: L)) r (fits (four u x v y :: L)) d := by
        refine q.sp.2.restrict (.refl _) ?_
        intro s _ h
        obtain ⟨he,hL⟩ := fits_cons.mp h
        exact ⟨fits_cons.mpr ⟨he.1, fits_cons.mpr ⟨he.2.2,hL⟩⟩,he.2.1⟩
      have ha' : Allowed true (four u x v y :: L) :=
        allow_cons.mpr ⟨by simp [Block.keys], (allow_cons.mp (allow_cons.mp q.good).2).2⟩
      have h := ih (four u x v y :: L) q.nd q.size ha' t
      simp only [paid, Block.keys, List.length_cons, List.length_nil] at h ⊢
      omega

theorem openUnique (hx : OpenEnd wide b x) (hy : OpenEnd wide b y) : x = y := by
  cases hx <;> cases hy <;> rfl

theorem nextStep (G : Goals wide n r M) (ih : Bound wide n r M d)
    (q : Step wide n r d L x y) : M ≤ d + 1 + paid L := by
  obtain ⟨a, R, p, hm⟩ := focus q.left
  rw [permPaid p]
  have qa := q.move p
  rcases classify G qa hm with h | ha
  · exact h
  have hy := qa.right
  rw [keys_cons, List.mem_append] at hy
  rcases hy with hy | hy
  · rcases classify G qa.flip hy with h | h
    · exact h
    · exact False.elim (q.ne (openUnique ha h))
  obtain ⟨b, T, p', hm'⟩ := focus hy
  have qb := qa.move (p'.cons a)
  have sw := List.Perm.swap b a T
  rw [permPaid (p'.cons a)]
  rcases classify G (qb.flip.move sw) hm' with h | hb
  · rwa [permPaid sw]
  · exact merge ih qb ha hb

theorem depthBound (G : Goals wide n r M) (d : Nat) : Bound wide n r M d := by
  induction d with
  | zero =>
    intro L hd hs ha t
    cases t with
    | done x hc => exact False.elim (noLeaf hd ha (hs.symm ▸ G.big) hc)
  | succ d ih =>
    intro L hd hs ha t
    cases t with
    | done x hc => exact False.elim (noLeaf hd ha (hs.symm ▸ G.big) hc)
    | ask x y hx hy tl tr =>
      by_cases e : x = y
      · subst y
        have h := ih L hd hs ha (tr.restrict (.refl _) fun _ _ h => ⟨h,Nat.lt_irrefl _⟩)
        omega
      · exact nextStep G ih ⟨hd,hs,ha,hx,hy,e,splitOfAsk tl tr⟩

theorem isolated (K : List Key) (wide : Bool) :
    keys (K.map one) = K ∧ paid (K.map one) = 0 ∧ Allowed wide (K.map one) := by
  induction K with
  | nil => simp [keys, paid, Allowed]
  | cons a K ih =>
    simp only [List.map_cons, keys_cons, paid, allow_cons, Block.keys, ih.1, ih.2.1, ih.2.2]
    cases wide <;> simp

theorem recurrence (G : Goals wide n r M) : Lower n r M := by
  intro K d hd hs t
  obtain ⟨e, p, ha⟩ := isolated K wide
  have h := depthBound G d (K.map one) (e.symm ▸ hd) (by rwa [e]) ha
    (t.restrict (by rw [e]) (fun _ _ _ => trivial))
  simpa [p] using h

-- End of the depth induction.

/-! Convenient forms of the two classical recurrence inequalities. -/

variable {A B C : Nat}

theorem Lower.weaken (h : Lower n r A) (e : B ≤ A) : Lower n r B :=
  fun nd len t => Nat.le_trans e (h nd len t)

/-- Knuth, 5.3.3, exercise 26(a), for the comparison-tree problem V. -/
theorem exercise26a (hn : 3 ≤ n) (hr : 2 ≤ r) (ht : r + 1 ≤ n)
    (a : Lower (n-1) r A) (b : Lower (n-1) (r-1) B) :
    Lower n r (min (2+A) (2+B)) := by
  apply recurrence (wide := false)
  exact ⟨hn, hr, ht, a.weaken (by omega), b.weaken (by simp; omega), by simp⟩

/-- Exercise 26(b), mirrored to rank r counted from the smallest. -/
theorem exercise26b (hn : 5 ≤ n) (hr : 2 ≤ r) (ht : r + 2 ≤ n)
    (a : Lower (n-1) r A) (b : Lower (n-1) (r-1) B) (c : Lower (n-2) r C) :
    Lower n r (min (2+A) (min (3+B) (3+C))) := by
  apply recurrence (wide := true)
  exact ⟨hn, hr, ht, a.weaken (by omega), b.weaken (by simp; omega),
    fun _ => c.weaken (by omega)⟩

/-- Even the first comparison can be made uninformative by assigning
one of its endpoints a chosen extreme. This proves both forms of +1. -/
theorem transfer (lo : Bool) (hr : 1 ≤ r) (ht : r ≤ n) (a : Lower n r A) :
    Lower (n+1) (r + bump lo) (A+1) := by
  intro K d hd hs t
  cases t with
  | done x hc =>
    obtain ⟨hx, _⟩ := hc _ (descValid hd) trivial
    obtain ⟨l,u,rfl⟩ := List.append_of_mem hx
    have p := List.perm_middle (a := x) (l₁ := l) (l₂ := u)
    have p' := p.trans (List.perm_append_comm (l₁ := [x]) (l₂ := l ++ u))
    have hi := (hc _ ((descValid (p.nodup hd)).reorder p.symm) trivial).2
    have low := (hc _ ((descValid (p'.nodup hd)).reorder p'.symm) trivial).2
    rw [descRight _ (List.nodup_cons.mp (p.nodup hd)).1] at low
    simp [descending] at hi low
    simp at hs
    omega
  | @ask _ d x y hx hy tl tr =>
    obtain ⟨l,u,rfl⟩ := List.append_of_mem hx
    have p := List.perm_middle (a := x) (l₁ := l) (l₂ := u)
    obtain ⟨hx',hd'⟩ := List.nodup_cons.mp (p.nodup hd)
    have sz : (l ++ u).length = n := by
      have := p.length_eq
      rw [List.length_cons, hs] at this
      omega
    have small : Can (l ++ u) r Free d := by
      rcases List.mem_cons.mp (p.mem_iff.mp hy) with e | hy'
      · subst y
        have h := tr.restrict (Q := Free) p (fun _ _ h => ⟨h, Nat.lt_irrefl _⟩)
        exact h.pin hx' hr (by omega) (fun _ _ _ => trivial)
      · cases lo with
        | true =>
          have h := tl.restrict (Q := fun s => s x < s y) p (fun _ _ h => ⟨trivial,h⟩)
          exact h.pin hx' hr (by omega) (fun _ h _ => h.atMin hx' hy')
        | false =>
          have h := tr.restrict (Q := fun s => s y < s x) p
            (fun _ _ h => ⟨trivial, Nat.not_lt_of_ge (Nat.le_of_lt h)⟩)
          exact h.pin hx' hr (by omega) (fun _ h _ => h.atMax hx' hy')
    exact Nat.succ_le_succ (a hd' sz small)

theorem keepRank (hr : 1 ≤ r) (ht : r ≤ n) (a : Lower n r A) :
    Lower (n+1) r (A+1) := transfer false hr ht a

theorem raiseRank (hr : 1 ≤ r) (ht : r ≤ n) (a : Lower n r A) :
    Lower (n+1) (r+1) (A+1) := transfer true hr ht a

-- End of the general recurrence results.

/-! Bridge to literal trees and *realized* path lengths. This also makes
the external statements independent of the bookkeeping used above. -/

inductive Tree
  | leaf (out : Key)
  | ask (x y : Key) (yes no : Tree)

def Tree.legal (K : List Key) : Tree → Prop
  | .leaf _ => True
  | .ask x y l u => x ∈ K ∧ y ∈ K ∧ l.legal K ∧ u.legal K

def Tree.run (s : Order) : Tree → Key
  | .leaf x => x
  | .ask x y l u => if s x < s y then l.run s else u.run s

def Tree.cost (s : Order) : Tree → Nat
  | .leaf _ => 0
  | .ask x y l u => (if s x < s y then l.cost s else u.cost s) + 1

def Witness (K : List Key) (r : Nat) (P : Info) (d : Nat) (t : Tree) : Prop :=
  t.legal K ∧ ∀ s, Valid K s → P s →
    (t.run s ∈ K ∧ s (t.run s) = r) ∧ t.cost s ≤ d

theorem Can.witness (h : Can K r P d) : ∃ t, Witness K r P d t := by
  induction h with
  | done a hc => exact ⟨.leaf a, trivial, fun s hs h => ⟨hc s hs h, Nat.zero_le _⟩⟩
  | ask x y hx hy _ _ il ir =>
    obtain ⟨l,hl,el⟩ := il
    obtain ⟨u,hu,eu⟩ := ir
    refine ⟨.ask x y l u, ⟨hx,hy,hl,hu⟩, ?_⟩
    intro s hs hp
    by_cases h : s x < s y
    · obtain ⟨e,b⟩ := el s hs ⟨hp,h⟩
      simp only [Tree.run, Tree.cost, if_pos h]
      exact ⟨e, Nat.succ_le_succ b⟩
    · obtain ⟨e,b⟩ := eu s hs ⟨hp,h⟩
      simp only [Tree.run, Tree.cost, if_neg h]
      exact ⟨e, Nat.succ_le_succ b⟩

theorem Witness.can {t : Tree} (h : Witness K r P d t) : Can K r P d := by
  induction t generalizing P d with
  | leaf x => exact .done x fun s hs h' => (h.2 s hs h').1
  | ask x y l u il ir =>
    obtain ⟨⟨hx,hy,hl,hu⟩,hc⟩ := h
    cases d with
    | zero =>
      refine .done x fun s hs hp => ?_
      have bad := (hc s hs hp).2
      simp [Tree.cost] at bad
    | succ d =>
      refine .ask x y hx hy (il ⟨hl,?_⟩) (ir ⟨hu,?_⟩)
      · intro s hs hp
        simpa only [Tree.run, Tree.cost, if_pos hp.2, Nat.succ_le_succ_iff] using (hc s hs hp.1)
      · intro s hs hp
        simpa only [Tree.run, Tree.cost, if_neg hp.2, Nat.succ_le_succ_iff] using (hc s hs hp.1)

theorem can_iff : Can K r P d ↔ ∃ t, Witness K r P d t :=
  ⟨Can.witness, fun ⟨_,h⟩ => h.can⟩

/-- Only legitimate comparisons are used and the correct input label
is returned on every permutation of the ranks 1,...,n. -/
def Solves (n r : Nat) (t : Tree) : Prop :=
  t.legal (List.range n) ∧ ∀ s, Valid (List.range n) s →
    t.run s ∈ List.range n ∧ s (t.run s) = r

def Needs (n r b : Nat) : Prop :=
  ∀ t, Solves n r t → ∃ s, Valid (List.range n) s ∧ b ≤ t.cost s

def Achieves (n r b : Nat) : Prop :=
  ∃ t, Solves n r t ∧ ∀ s, Valid (List.range n) s → t.cost s ≤ b

/-- Translate an algorithm on any list of distinct labels to 0,...,n-1. -/
theorem canon (hd : K.Nodup) (hs : K.length = n) (t : Can K r Free d) :
    Upper n r d := by
  subst n
  let pred : Nat → Nat := fun i => i - 1
  have e : (List.range' 1 K.length).map pred = List.range K.length := by
    have hh := List.map_add_range' (a := 1) 0 K.length 1
    rw [List.range_eq_range', ← Nat.add_zero 1, ← hh, List.map_map]
    have hi : (pred ∘ (fun i => 1 + i)) = id := by
      funext i
      simp [pred]
    rw [hi, List.map_id]
  refine t.rename (pred ∘ descending K) ?_ (fun _ _ _ => trivial)
  rw [← List.map_map, ← e]
  exact List.Perm.map pred (descValid hd)

theorem lower_iff : Lower n r M ↔ Needs n r M := by
  constructor
  · intro h t ht
    have nd : (List.range n).Nodup := List.nodup_range
    by_cases hm : M = 0
    · exact ⟨_, descValid nd, hm ▸ Nat.zero_le _⟩
    apply Classical.byContradiction
    intro hn
    have w : Witness (List.range n) r Free (M-1) t := by
      refine ⟨ht.1,fun s hs _ => ⟨ht.2 s hs,?_⟩⟩
      have hh : ¬ M ≤ t.cost s := fun eg => hn ⟨s,hs,eg⟩
      omega
    have := h nd List.length_range w.can
    omega
  · intro h K d hd hs t
    obtain ⟨u,hu,hc⟩ := (canon hd hs t).witness
    obtain ⟨s,hv,he⟩ := h u ⟨hu, fun s hs => (hc s hs trivial).1⟩
    exact Nat.le_trans he (hc s hv trivial).2

theorem upper_iff : Upper n r M ↔ Achieves n r M := by
  constructor
  · intro h
    obtain ⟨u,hu,hc⟩ := h.witness
    exact ⟨u, ⟨hu, fun s hs => (hc s hs trivial).1⟩, fun s hs => (hc s hs trivial).2⟩
  · rintro ⟨t,ht,hc⟩
    exact Witness.can (t := t) ⟨ht.1, fun s hs _ => ⟨ht.2 s hs,hc s hs⟩⟩

theorem exact_iff : Exact n r M ↔ Needs n r M ∧ Achieves n r M :=
  and_congr lower_iff upper_iff

-- End of the concrete-tree semantics.

/-! Applications. ALL numerical inputs attributed to the literature appear
as explicit parameters. No database or certificate has been loaded here.

SEA = Dörrer et al., SEA 2025, Table 3 (only the lower-bound sides).
Cremer = J. Cremer, arXiv:2610.18740, Theorem 3 (upper-bound sides).
-/

/-- Direct calculation, using 6/16 >= 27 as an additional input. -/
theorem sixthDirect (sea6_16 : Needs 16 6 27) (sea5_16 : Needs 16 5 26)
    (sea6_15 : Needs 15 6 26) : Needs 17 6 29 := by
  apply lower_iff.mp
  exact exercise26b (n := 17) (r := 6) (A := 27) (B := 26) (C := 26)
    (by decide) (by decide) (by decide)
    (lower_iff.mpr sea6_16) (lower_iff.mpr sea5_16) (lower_iff.mpr sea6_15)

/-- The 6/16 input follows from 6/15. Only two smaller lower bounds remain. -/
theorem sixthLower (sea6_15 : Needs 15 6 26) (sea5_16 : Needs 16 5 26) :
    Needs 17 6 29 := by
  have h : Lower 16 6 27 := keepRank (by decide) (by decide) (lower_iff.mpr sea6_15)
  exact sixthDirect (lower_iff.mp h) sea5_16 sea6_15

theorem sixthExact (sea6_15 : Needs 15 6 26) (sea5_16 : Needs 16 5 26)
    (cremer6 : Achieves 17 6 29) : Needs 17 6 29 ∧ Achieves 17 6 29 :=
  ⟨sixthLower sea6_15 sea5_16, cremer6⟩

/-- A second route eliminates ALL 16-key table inputs. -/
theorem fifthOf16 (sea5_14 : Needs 14 5 23) (sea4_15 : Needs 15 4 23) :
    Needs 16 5 26 := by
  have h : Lower 14 5 23 := lower_iff.mpr sea5_14
  have h' : Lower 15 5 24 := keepRank (by decide) (by decide) h
  apply lower_iff.mp
  exact exercise26b (n := 16) (r := 5) (A := 24) (B := 23) (C := 23)
    (by decide) (by decide) (by decide) h' (lower_iff.mpr sea4_15) h

theorem sixthExactFrom15 (sea5_14 : Needs 14 5 23) (sea4_15 : Needs 15 4 23)
    (sea6_15 : Needs 15 6 26) (cremer6 : Achieves 17 6 29) :
    Needs 17 6 29 ∧ Achieves 17 6 29 :=
  sixthExact sea6_15 (fifthOf16 sea5_14 sea4_15) cremer6

/-- Median: two +1 transfers followed by 26(a). This uses no rank-6 premise. -/
theorem ninthLower (sea8_15 : Needs 15 8 27) : Needs 17 9 30 := by
  have h : Lower 15 8 27 := lower_iff.mpr sea8_15
  have h8 : Lower 16 8 28 := keepRank (by decide) (by decide) h
  have h9 : Lower 16 9 28 := raiseRank (by decide) (by decide) h
  apply lower_iff.mp
  exact exercise26a (n := 17) (r := 9) (A := 28) (B := 28)
    (by decide) (by decide) (by decide) h9 h8

theorem ninthBounds (sea8_15 : Needs 15 8 27) (cremer9 : Achieves 17 9 31) :
    Needs 17 9 30 ∧ Achieves 17 9 31 :=
  ⟨ninthLower sea8_15, cremer9⟩

theorem incompatible (h : Needs n r A) (lt : B < A) : ¬ Achieves n r B := by
  rintro ⟨t,ht,hu⟩
  obtain ⟨s,hs,hb⟩ := h t ht
  exact Nat.not_lt_of_ge (Nat.le_trans hb (hu s hs)) lt

/-- In particular, 29 comparisons cannot solve the median under its premise. -/
theorem ninthNot29 (sea8_15 : Needs 15 8 27) : ¬ Achieves 17 9 29 :=
  incompatible (ninthLower sea8_15) (by decide)

-- End of the conditional applications.

/-! Kernel-checked controls without literature premises. The upper
witnesses use actual trees, not a lookup table. -/
namespace Controls

theorem single : Lower 1 1 0 := fun _ _ _ => Nat.zero_le _

theorem twoSmall : Lower 2 1 1 := keepRank (by decide) (by decide) single
theorem twoLarge : Lower 2 2 1 := raiseRank (by decide) (by decide) single

theorem three : Lower 3 2 3 :=
  exercise26a (n := 3) (r := 2) (A := 1) (B := 1)
    (by decide) (by decide) (by decide) twoLarge twoSmall

theorem fourSmall : Lower 4 1 3 :=
  keepRank (n := 3) (r := 1) (by decide) (by decide)
    (keepRank (by decide) (by decide) twoSmall)

theorem fourSecond : Lower 4 2 4 := keepRank (by decide) (by decide) three

theorem five : Lower 5 2 6 :=
  exercise26b (n := 5) (r := 2) (A := 4) (B := 3) (C := 3)
    (by decide) (by decide) (by decide) fourSecond fourSmall three

theorem threeUp : Upper 3 2 3 := by
  let L : Forest := [pair 0 1, one 2]
  have t : Can (keys L) 2 (fits L) 2 := by
    refine .ask 2 1 (by decide) (by decide) (.done 1 ?_)
      (.ask 2 0 (by decide) (by decide) (.done 2 ?_) (.done 0 ?_))
    all_goals
      intro s hs hp
      refine ⟨by decide,?_⟩
      change Valid [0,1,2] s at hs
      have h0 := hs.bound (x := 0) (by decide)
      have h1 := hs.bound (x := 1) (by decide)
      have h2 := hs.bound (x := 2) (by decide)
      have h02 := hs.ne (x := 0) (y := 2) (by decide) (by decide) (by decide)
      have h12 := hs.ne (x := 1) (y := 2) (by decide) (by decide) (by decide)
      simp [L, Block.ok, Free, fits] at hp
      simp only [List.length_cons, List.length_nil] at h0 h1 h2
      omega
  exact rebuild (L := L) (by decide) t

/-- After rebuilding the four-block, compare the isolated label with
the known minimum. If that minimum remains first, minimize the three
remaining candidates for second. -/
theorem fiveUp : Upper 5 2 6 := by
  let L : Forest := [four 0 1 2 3, one 4]
  have t : Can (keys L) 2 (fits L) 3 := by
    refine .ask 4 3 (by decide) (by decide) (.done 3 ?_)
      (.ask 1 2 (by decide) (by decide)
        (.ask 1 4 (by decide) (by decide) (.done 1 ?_) (.done 4 ?_))
        (.ask 2 4 (by decide) (by decide) (.done 2 ?_) (.done 4 ?_)))
    all_goals
      intro s hs hp
      refine ⟨by decide,?_⟩
      change Valid [0,1,2,3,4] s at hs
      have h0 := hs.bound (x := 0) (by decide)
      have h1 := hs.bound (x := 1) (by decide)
      have h2 := hs.bound (x := 2) (by decide)
      have h3 := hs.bound (x := 3) (by decide)
      have h4 := hs.bound (x := 4) (by decide)
      have h02 := hs.ne (x := 0) (y := 2) (by decide) (by decide) (by decide)
      have h04 := hs.ne (x := 0) (y := 4) (by decide) (by decide) (by decide)
      have h12 := hs.ne (x := 1) (y := 2) (by decide) (by decide) (by decide)
      have h14 := hs.ne (x := 1) (y := 4) (by decide) (by decide) (by decide)
      have h24 := hs.ne (x := 2) (y := 4) (by decide) (by decide) (by decide)
      have h34 := hs.ne (x := 3) (y := 4) (by decide) (by decide) (by decide)
      simp [L, Block.ok, Free, fits] at hp
      simp only [List.length_cons, List.length_nil] at h0 h1 h2 h3 h4
      omega
  exact rebuild (L := L) (by decide) t

theorem tightThree : Needs 3 2 3 ∧ Achieves 3 2 3 :=
  exact_iff.mp ⟨three,threeUp⟩

theorem tightFive : Needs 5 2 6 ∧ Achieves 5 2 6 :=
  exact_iff.mp ⟨five,fiveUp⟩

theorem rejectOvercharge : ¬ Needs 3 2 4 ∧ ¬ Needs 5 2 7 :=
  ⟨fun h => incompatible h (by decide : 3 < 4) tightThree.2,
   fun h => incompatible h (by decide : 6 < 7) tightFive.2⟩

theorem rejectUnderbudget : ¬ Achieves 3 2 2 ∧ ¬ Achieves 5 2 5 :=
  ⟨incompatible tightThree.1 (by decide), incompatible tightFive.1 (by decide)⟩

end Controls

-- End of the kernel controls.

/-! The recurrence can be used solely in terms of actual paths. -/
theorem needs26a (hn : 3 ≤ n) (hr : 2 ≤ r) (ht : r + 1 ≤ n)
    (a : Needs (n-1) r A) (b : Needs (n-1) (r-1) B) :
    Needs n r (min (2+A) (2+B)) :=
  lower_iff.mp (exercise26a hn hr ht (lower_iff.mpr a) (lower_iff.mpr b))

theorem needs26b (hn : 5 ≤ n) (hr : 2 ≤ r) (ht : r + 2 ≤ n)
    (a : Needs (n-1) r A) (b : Needs (n-1) (r-1) B) (c : Needs (n-2) r C) :
    Needs n r (min (2+A) (min (3+B) (3+C))) :=
  lower_iff.mp (exercise26b hn hr ht (lower_iff.mpr a) (lower_iff.mpr b) (lower_iff.mpr c))

theorem plusThree (hr : 1 ≤ r) (ht : r ≤ n) (a : Needs n r A) :
    Needs (n+2) (r+1) (A+3) := by
  have b : Lower n r A := lower_iff.mpr a
  have c : Lower (n+2) (r+1) (min (2+(A+1)) (2+(A+1))) :=
    exercise26a (n := n+2) (r := r+1) (A := A+1) (B := A+1)
      (by omega) (by omega) (by omega) (raiseRank hr ht b) (keepRank hr ht b)
  exact lower_iff.mp (c.weaken (by omega))

/- The following commands report signatures and transitive dependencies.
   The numerical premises are theorem arguments and thus shown by #check. -/
#check @needs26a
#check @needs26b
#check @plusThree
#check sixthDirect
#check sixthLower
#check sixthExact
#check fifthOf16
#check sixthExactFrom15
#check ninthBounds
#check ninthNot29
#check Controls.tightThree
#check Controls.tightFive
#check Controls.rejectOvercharge
#check Controls.rejectUnderbudget

#print axioms Can.pin
#print axioms noLeaf
#print axioms rebuild
#print axioms Step.both
#print axioms classify
#print axioms depthBound
#print axioms recurrence
#print axioms exercise26a
#print axioms exercise26b
#print axioms transfer
#print axioms can_iff
#print axioms lower_iff
#print axioms upper_iff
#print axioms exact_iff
#print axioms needs26a
#print axioms needs26b
#print axioms plusThree
#print axioms sixthDirect
#print axioms sixthLower
#print axioms sixthExact
#print axioms fifthOf16
#print axioms sixthExactFrom15
#print axioms ninthLower
#print axioms ninthBounds
#print axioms ninthNot29
#print axioms Controls.tightThree
#print axioms Controls.tightFive
#print axioms Controls.rejectOvercharge
#print axioms Controls.rejectUnderbudget

end Selection
