import Selection

/-!
Verified local checker for upper bounds. Nodes describe a subproblem on a list
of surviving positions. All counts refer to the *original* target, even after
the survivor list shrinks. The counts need not be recomputed by the algorithm.
-/
set_option autoImplicit false
namespace Graph
open Selection

structure Node where
  size : Nat
  below : Nat
  above : Nat
  depth : Nat
  down : Nat
  deriving Repr, DecidableEq

/-- Child slots are five-bit parent indices, beginning at the low end.
The other two masks identify discarded positions. -/
structure Link where
  slots : Nat
  low : Nat
  high : Nat
  deriving Repr

def bit (w k : Nat) : Bool := ((w >>> k) &&& 1) == 1
def Link.img (e : Link) (x : Nat) : Nat := (e.slots >>> (5*x)) &&& 31
def Node.idx (v : Node) := List.range v.size
def Node.lt (v : Node) (x y : Nat) := bit v.down (17*y+x)
def Link.small (e : Link) (p : Node) := p.idx.filter (bit e.low)
def Link.large (e : Link) (p : Node) := p.idx.filter (bit e.high)

def before (r : Nat) (s : Order) (x : Key) := decide (s x < r)
def after (r : Nat) (s : Order) (x : Key) := decide (r < s x)

structure Fits (v : Node) (s : Order) (r : Nat) : Prop where
  rel : ∀ i ∈ v.idx, ∀ j ∈ v.idx, v.lt i j → s i < s j
  less : v.idx.countP (before r s) = v.below
  more : v.idx.countP (after r s) = v.above

structure Label (K : List Key) (v : Node) (f : Key → Key) : Prop where
  mem : ∀ i ∈ v.idx, f i ∈ K
  inj : ∀ i ∈ v.idx, ∀ j ∈ v.idx, f i = f j → i = j

def Good (v : Node) : Prop :=
  ∀ (K : List Key) (r : Nat) (f : Key → Key) (P : Info), Label K v f →
    (∀ s, Valid K s → P s → Fits v (s ∘ f) r) → Can K r P v.depth

/-- Known strict comparisons after observing a < b. Every new path uses the
added edge at most once. Only soundness of these consequences is needed. -/
def post (p : Node) (a b x y : Nat) : Bool :=
  p.lt x y || (((x == a) || p.lt x a) && ((b == y) || p.lt b y))

def edge (p c : Node) (a b : Nat) (e : Link) : Bool :=
  let lo := e.small p
  let hi := e.large p
  (p.depth > c.depth) &&
  ((c.idx.map e.img ++ lo ++ hi).isPerm p.idx) &&
  (p.below == c.below + lo.length) &&
  (p.above == c.above + hi.length) &&
  (lo.all (fun x => p.above < p.idx.countP (post p a b x))) &&
  (hi.all (fun x => p.below < p.idx.countP (fun y => post p a b y x))) &&
  (c.idx.all (fun i => c.idx.all (fun j =>
    !(c.lt i j) || post p a b (e.img i) (e.img j))))

def branch (p l u : Node) (a b : Nat) (yes no : Link) : Bool :=
  (a < p.size) && (b < p.size) && (a != b) &&
  edge p l a b yes && edge p u b a no

variable {p c l u : Node} {e : Link} {K : List Key} {f s : Order} {r a b x y : Nat}

theorem forced (h : Fits p s r) (ha : a ∈ p.idx) (hb : b ∈ p.idx)
    (lt : s a < s b) (hx : x ∈ p.idx) (hy : y ∈ p.idx)
    (g : post p a b x y) : s x < s y := by
  simp only [post,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  rcases g with g | ⟨g1,g2⟩
  · exact h.rel _ hx _ hy g
  · have l : s x ≤ s a := g1.elim (fun h => h ▸ Nat.le_refl _) (fun h' =>
      Nat.le_of_lt (h.rel _ hx _ ha h'))
    have u : s b ≤ s y := g2.elim (fun h => h ▸ Nat.le_refl _) (fun h' =>
      Nat.le_of_lt (h.rel _ hb _ hy h'))
    omega

private theorem monoCount {A B : Nat → Bool} (L : List Nat)
    (imp : ∀ i ∈ L, A i → B i) : L.countP A ≤ L.countP B := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have e := imp i List.mem_cons_self
    have := ih (fun j hj => imp j (List.mem_cons_of_mem _ hj))
    rw [List.countP_cons,List.countP_cons]
    split <;> split <;> first | omega | grind

private theorem inject {L : List Nat} (h : (L.map f).Nodup)
    (hx : x ∈ L) (hy : y ∈ L) (he : f x = f y) : x = y := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with e | hy'
    · exact e.symm
    · exact False.elim (ha (he.symm ▸ List.mem_map_of_mem hy'))
    · subst y
      exact False.elim (ha (he ▸ List.mem_map_of_mem hx'))
    · exact ih hl hx' hy'

structure Checked (p c : Node) (a b : Nat) (e : Link) : Prop where
  time : c.depth < p.depth
  perm : (c.idx.map e.img ++ e.small p ++ e.large p).Perm p.idx
  ls : p.below = c.below + (e.small p).length
  gs : p.above = c.above + (e.large p).length
  low : ∀ x ∈ e.small p, p.above < p.idx.countP (post p a b x)
  high : ∀ x ∈ e.large p, p.below < p.idx.countP (fun y => post p a b y x)
  rel : ∀ i ∈ c.idx, ∀ j ∈ c.idx, c.lt i j → post p a b (e.img i) (e.img j)

theorem checked (h : edge p c a b e) : Checked p c a b e := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq,List.isPerm_iff,beq_iff_eq,
    List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨t,perm⟩,ls⟩,gs⟩,lo⟩,hi⟩,rel⟩ := h
  refine ⟨t,perm,ls,gs,lo,hi,fun i hi j hj g => ?_⟩
  exact (rel i hi j hj).resolve_left (by simp [g])

theorem Checked.mem (h : Checked p c a b e) (hx : x ∈ c.idx) : e.img x ∈ p.idx :=
  h.perm.mem_iff.mp (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx)))

theorem Checked.label (h : Checked p c a b e) (ok : Label K p f) :
    Label K c (f ∘ e.img) := by
  have nd := h.perm.symm.nodup List.nodup_range
  have hi := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  exact ⟨fun _ hx => ok.mem _ (h.mem hx), fun _ hx _ hy eq =>
    inject hi hx hy (ok.inj _ (h.mem hx) _ (h.mem hy) eq)⟩

theorem Checked.shrink (h : Checked p c a b e) (ha : a ∈ p.idx) (hb : b ∈ p.idx)
    (hs : Fits p s r) (lt : s a < s b) : Fits c (s ∘ e.img) r := by
  have small : ∀ x ∈ e.small p, s x < r := by
    intro x hx
    apply Classical.byContradiction
    intro bad
    have hx' := (List.mem_filter.mp hx).1
    have le : p.idx.countP (post p a b x) ≤ p.idx.countP (after r s) := by
      apply monoCount
      intro i hi g
      have := forced hs ha hb lt hx' hi g
      simp only [after,decide_eq_true_eq]
      omega
    rw [hs.more] at le
    exact Nat.not_lt_of_ge le (h.low x hx)
  have large : ∀ x ∈ e.large p, r < s x := by
    intro x hx
    apply Classical.byContradiction
    intro bad
    have hx' := (List.mem_filter.mp hx).1
    have le : p.idx.countP (fun y => post p a b y x) ≤ p.idx.countP (before r s) := by
      apply monoCount
      intro i hi g
      have := forced hs ha hb lt hi hx' g
      simp only [before,decide_eq_true_eq]
      omega
    rw [hs.less] at le
    exact Nat.not_lt_of_ge le (h.high x hx)
  constructor
  · intro i hi j hj g
    change s (e.img i) < s (e.img j)
    exact forced hs ha hb lt (h.mem hi) (h.mem hj) (h.rel _ hi _ hj g)
  · have l : (e.small p).countP (before r s) = (e.small p).length :=
      List.countP_eq_length.mpr (fun x hx => decide_eq_true (small x hx))
    have u : (e.large p).countP (before r s) = 0 :=
      List.countP_eq_zero.mpr (fun x hx =>
        fun g => Nat.lt_asymm (large x hx) (of_decide_eq_true g))
    have eq := h.perm.countP_eq (before r s)
    rw [List.countP_append,List.countP_append,List.countP_map,l,u,hs.less,h.ls,Nat.add_zero] at eq
    exact Nat.add_right_cancel eq
  · have l : (e.small p).countP (after r s) = 0 :=
      List.countP_eq_zero.mpr (fun x hx =>
        fun g => Nat.lt_asymm (small x hx) (of_decide_eq_true g))
    have u : (e.large p).countP (after r s) = (e.large p).length :=
      List.countP_eq_length.mpr (fun x hx => decide_eq_true (large x hx))
    have eq := h.perm.countP_eq (after r s)
    rw [List.countP_append,List.countP_append,List.countP_map,l,u,hs.more,h.gs,Nat.add_zero] at eq
    exact Nat.add_right_cancel eq

end Graph

namespace Graph
open Selection

def terminal : Node := ⟨1,0,0,0,0⟩
def root : Node := ⟨17,5,11,29,0⟩

theorem leaf : Good terminal := by
  intro K r f P ok sound
  have hm : 0 ∈ terminal.idx := by decide
  refine .done (f 0) fun s hs h => ⟨ok.mem _ hm,?_⟩
  have g := sound s hs h
  have l := List.countP_eq_zero.mp g.less 0 hm
  have u := List.countP_eq_zero.mp g.more 0 hm
  simp only [before, after, Function.comp_apply,decide_eq_true_eq] at l u
  omega

variable {K : List Key} {P Q : Info} {r a b d k : Nat} {f : Order}
    {p c l u : Node} {e : Link}

theorem pad (w : Can K r P d) (le : d ≤ k) : Can K r P k := by
  induction le with
  | refl => exact w
  | step _ ih => exact ih.more

theorem descend (child : Good c) (h : Checked p c a b e)
    (ok : Label K p f) (ha : a ∈ p.idx) (hb : b ∈ p.idx)
    (sound : ∀ s, Valid K s → P s → Fits p (s ∘ f) r)
    (implies : ∀ s, Valid K s → Q s → P s ∧ s (f a) < s (f b)) :
    Can K r Q (p.depth - 1) := by
  have := h.time
  apply pad (d := c.depth) _ (by omega)
  apply child K r (f ∘ e.img) Q (h.label ok)
  intro s hs hp
  have g := implies s hs hp
  exact h.shrink ha hb (sound s hs g.1) g.2

theorem combine (left : Good l) (right : Good u) (a b : Nat) (yes no : Link)
    (pass : branch p l u a b yes no) : Good p := by
  intro K r f P ok sound
  simp only [branch,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at pass
  obtain ⟨⟨⟨⟨ha,hb⟩,hne⟩,hl⟩,hu⟩ := pass
  have ma : a ∈ p.idx := List.mem_range.mpr ha
  have mb : b ∈ p.idx := List.mem_range.mpr hb
  have xa := ok.mem _ ma
  have xb := ok.mem _ mb
  have lt := (checked hl).time
  rw [show p.depth = (p.depth-1)+1 by omega]
  refine .ask (f a) (f b) xa xb (descend left (checked hl) ok ma mb sound ?_)
    (descend right (checked hu) ok mb ma sound ?_)
  · exact fun _ _ g => g
  · intro s hs h
    have := hs.ne xa xb (fun e => hne (ok.inj _ ma _ mb e))
    exact ⟨h.1,by have := h.2; omega⟩

theorem finish (h : Good root) : Achieves 17 6 29 := by
  apply upper_iff.mp
  apply h _ _ id _ ⟨fun _ h => h,fun _ _ _ _ e => e⟩
  intro s hs _
  constructor
  · intro i _ j _ bad
    change bit 0 (17*j+i) = true at bad
    simp [bit] at bad
  · have g := hs.countP_eq (fun x => decide (x < 6))
    rw [List.countP_map] at g
    exact g.trans (by decide)
  · have g := hs.countP_eq (fun x => decide (6 < x))
    rw [List.countP_map] at g
    exact g.trans (by decide)

#check @combine
#check finish
#print axioms checked
#print axioms forced
#print axioms Checked.shrink
#print axioms Checked.label
#print axioms leaf
#print axioms combine
#print axioms finish

end Graph
