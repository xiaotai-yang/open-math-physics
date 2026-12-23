import GibbsDepth.SerialUpdateAux

/-!
# The serial executor

A **serial program** (`SerialStep`) is a list of steps that are known when the circuit is written down. Every step
is a fixed operator `A` with a block on a small region of the torus, applied if the key has a property `P` that
reads few digits of the key. The operator of the program is the average over the key of the ordered product of
the steps (`serialOp`).

`serial_exec`: if every key activates steps on few sites in total (`touch`), the regions have a small radius, and the
registers fit into a small fraction of the torus, then lattice circuits `C` (Lemma 40 on a box, depth `C L`) and
`W` (depth `serialDepth`) give `letterProj Y 0 (W (C |0⟩)) = C (op |0⟩)` with `|Y| ≥ κ L²`. This is the hypothesis
of `CircuitState.update` and `exists_update_approx` for the vector `|0⟩`.

The abstract executor (`SerialExec.absCirc`) acts on the torus and on registers: the key with the spins of its
preparation, the work, and the flags of a tree of tests (`reuseTree`). Every step is a block under the control of
the key, which is only read. So for every key the data differs from zero only in the regions of the active steps
(`SerialExec.Good`), and the boxes have low weight. The registers are placed in one of two far boxes whose data is
compressed (`SerialUpdate.Frame`).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open WordPhase

/-! ### Serial programs -/

/-- **One step of a serial program.** The fixed operator `A` on the spins `e x` of a small region of the torus has
a block of depth `d` with `w` work spins. It is applied if the key has the property `P`, which reads only the digits
of `reads`. -/
structure SerialStep (L q : ℕ) [NeZero L] [NeZero q] (K : Type) (d w : ℕ) where
  X : Type
  [fintypeX : Fintype X]
  [decX : DecidableEq X]
  e : X ↪ Site L
  A : Op X q
  block : HasBlock d w 1 A
  P : Word K q → Prop
  reads : Finset K
  reads_iff : ∀ κ κ', (∀ i ∈ reads, κ i = κ' i) → (P κ ↔ P κ')

attribute [instance] SerialStep.fintypeX SerialStep.decX

namespace SerialStep
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} {d w : ℕ}

open Classical in
/-- The operator of a step for the key `κ`. -/
def op (s : SerialStep L q K d w) (κ : Word K q) : Op (Site L) q := if s.P κ then extendOp s.e s.A else 1

end SerialStep

section Program
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} [Fintype K] [DecidableEq K] {d w : ℕ}

/-- **The operator of a serial program**: the average over the key of the ordered product of the steps. The head
of the list is the leftmost factor. -/
def serialOp (p : Word K q → ℝ) (l : List (SerialStep L q K d w)) : Op (Site L) q :=
  ∑ κ, (p κ : ℂ) • (l.map fun s => s.op κ).prod

open Classical in
/-- The sites that the steps for the key `κ` may change. -/
def touch (l : List (SerialStep L q K d w)) (κ : Word K q) : Finset (Site L) :=
  univ.filter fun x => ∃ s ∈ l, s.P κ ∧ ∃ y, s.e y = x

theorem mem_touch {l : List (SerialStep L q K d w)} {κ : Word K q} {x : Site L} :
    x ∈ touch l κ ↔ ∃ s ∈ l, s.P κ ∧ ∃ y, s.e y = x := by
  classical
  unfold touch
  rw [mem_filter]
  exact and_iff_right (mem_univ x)

end Program

/-- Two boxes of side `N` at the offsets `0` and `2 N` are at distance at least `N + 1` if `4 N ≤ L`. -/
theorem SerialUpdate.dist_boxes {L N : ℕ} [NeZero L] (hN : 4 * N ≤ L) {x y : Site L}
    (hx : x ∈ box 0 0 N N) (hy : y ∈ box ((2 * N : ℕ) : ZMod L) ((2 * N : ℕ) : ZMod L) N N) :
    N + 1 ≤ Site.dist x y := by
  obtain ⟨i, hi, j, -, rfl⟩ := mem_box.mp hx
  obtain ⟨i', hi', j', -, rfl⟩ := mem_box.mp hy
  refine le_trans ?_ (Site.cyc_fst_le _ _)
  simp only
  have hle : 2 * N + i' ≤ L + i := by omega
  have e : (0 : ZMod L) + (i : ZMod L) - (((2 * N : ℕ) : ZMod L) + (i' : ZMod L)) =
      ((L + i - (2 * N + i') : ℕ) : ZMod L) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [ZMod.natCast_self]
  rw [e, cyc_eq_min, ZMod.val_natCast_of_lt (by omega)]
  omega


namespace SerialExec
open SerialUpdate

/-! ### The abstract executor -/

section Spins
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} [Fintype K] [DecidableEq K] {wK w k : ℕ}

/-- The spins of the abstract executor: the torus, the key with the spins of its preparation, the work, and the
flags of the tests. -/
abbrev Sp (L : ℕ) (K : Type) (wK w k : ℕ) := Site L ⊕ ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k))

variable (L K wK w k)

/-- The key and the spins of its preparation. -/
def prepE : K ⊕ Fin wK ↪ Sp L K wK w k := Function.Embedding.inl.trans Function.Embedding.inr

/-- The digits of the key. -/
def keyE : K ↪ Sp L K wK w k := Function.Embedding.inl.trans (prepE L K wK w k)

/-- The work spins. -/
def workE : Fin w ↪ Sp L K wK w k :=
  Function.Embedding.inl.trans (Function.Embedding.inr.trans Function.Embedding.inr)

/-- The flag of the level `j < k`. -/
def flagE (j : ℕ) : Sp L K wK w k := if h : j < k then Sum.inr (Sum.inr (Sum.inr ⟨j, h⟩)) else Sum.inl 0

/-- The torus and the key block. -/
def mainE : Site L ⊕ (K ⊕ Fin wK) ↪ Sp L K wK w k :=
  (Function.Embedding.refl (Site L)).sumMap Function.Embedding.inl

/-- The work spins as a set. -/
def wo : Finset (Sp L K wK w k) := univ.map (workE L K wK w k)

variable {L K wK w k}

/-- The key of a word. -/
def keyOf (u : Word (Sp L K wK w k) q) : Word K q := fun i => u (keyE L K wK w k i)

theorem flagE_of_lt {j : ℕ} (hj : j < k) :
    flagE L K wK w k j = Sum.inr (Sum.inr (Sum.inr ⟨j, hj⟩)) := dif_pos hj

theorem flagE_notMem {j : ℕ} (hj : j < k) :
    flagE L K wK w k j ∉ flagSet (wo L K wK w k) (flagE L K wK w k) j := by
  rw [flagSet, mem_union, mem_image, flagE_of_lt hj]
  rintro (h | ⟨i, hi, h⟩)
  · obtain ⟨a, -, ha⟩ := mem_map.mp h
    cases ha
  · rw [mem_range] at hi
    rw [flagE_of_lt (hi.trans hj)] at h
    have := Fin.ext_iff.mp (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)))
    simp at this
    omega

theorem flagSet_subset {j : ℕ} (hj : j ≤ k) :
    flagSet (wo L K wK w k) (flagE L K wK w k) j ⊆ univ.map (Function.Embedding.inr.trans Function.Embedding.inr :
      Fin w ⊕ Fin k ↪ Sp L K wK w k) := by
  intro y hy
  rcases mem_union.mp hy with h | h
  · obtain ⟨a, -, rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨Sum.inl a, mem_univ _, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    rw [mem_range] at hi
    rw [flagE_of_lt (hi.trans_le hj)]
    exact mem_map.mpr ⟨Sum.inr ⟨i, hi.trans_le hj⟩, mem_univ _, rfl⟩

theorem card_flagSet_le (j : ℕ) : #(flagSet (wo L K wK w k) (flagE L K wK w k) j) ≤ w + j := by
  refine (card_union_le _ _).trans (add_le_add ?_ ((card_image_le).trans ?_))
  · rw [wo, card_map, card_univ, Fintype.card_fin]
  · rw [card_range]

end Spins

/-! ### The steps -/

section Steps
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} [Fintype K] [DecidableEq K] {wK w k d : ℕ}

/-- The property of the key, read from a word of the abstract spins. -/
def stepP (s : SerialStep L q K d w) (u : Word (Sp L K wK w k) q) : Prop := s.P (keyOf u)

/-- The region of the step in the abstract spins. -/
def stepE (s : SerialStep L q K d w) : s.X ↪ Sp L K wK w k := s.e.trans Function.Embedding.inl

/-- The spins on which the circuit of a step acts. -/
def stepSet (s : SerialStep L q K d w) : Finset (Sp L K wK w k) :=
  s.reads.map (keyE L K wK w k) ∪ (univ.map (stepE s) ∪ wo L K wK w k)

theorem readsOn_stepP (s : SerialStep L q K d w) :
    ReadsOn (s.reads.map (keyE L K wK w k)) (stepP (wK := wK) (k := k) s) := fun u u' h =>
  s.reads_iff _ _ fun i hi => h _ (mem_map_of_mem _ hi)

theorem exists_stepCirc (s : SerialStep L q K d w) : ∃ G : Op (Sp L K wK w k) q,
    FreeDepthOn (stepSet s) (d * ((Fintype.card s.X + w + 1) * synthDepth q (#s.reads + 2))) G ∧
    letterProj (wo L K wK w k) 0 * G * letterProj (wo L K wK w k) 0 =
      controlled (stepP s) (extendOp (stepE s) s.A) * letterProj (wo L K wK w k) 0 ∧
    ∀ u u', G u' u ≠ 0 → (stepP s u ∧ AgreeOff (univ.map (stepE s) ∪ wo L K wK w k) u' u) ∨ u' = u := by
  have h := exists_step s.block (stepE s) (workE L K wK w k) (fun x j h => by cases h)
    (readsOn_stepP (wK := wK) (k := k) s) (by
      rw [disjoint_left]
      intro y hy hy'
      obtain ⟨i, -, rfl⟩ := mem_map.mp hy
      rcases mem_union.mp hy' with h | h
      · obtain ⟨x, -, hx⟩ := mem_map.mp h
        cases hx
      · obtain ⟨j, -, hj⟩ := mem_map.mp h
        cases hj)
  rw [card_map] at h
  exact h

/-- The circuit of a step. -/
def stepCirc (s : SerialStep L q K d w) : Op (Sp L K wK w k) q := Classical.choose (exists_stepCirc s)

theorem stepCirc_spec (s : SerialStep L q K d w) :
    FreeDepthOn (stepSet s) (d * ((Fintype.card s.X + w + 1) * synthDepth q (#s.reads + 2)))
      (stepCirc (wK := wK) (k := k) s) ∧
    letterProj (wo L K wK w k) 0 * stepCirc s * letterProj (wo L K wK w k) 0 =
      controlled (stepP s) (extendOp (stepE s) s.A) * letterProj (wo L K wK w k) 0 ∧
    ∀ u u', stepCirc (wK := wK) (k := k) s u' u ≠ 0 →
      (stepP s u ∧ AgreeOff (univ.map (stepE s) ∪ wo L K wK w k) u' u) ∨ u' = u :=
  Classical.choose_spec (exists_stepCirc s)

/-- The matrix element of a step is a family of operators chosen by the key. -/
theorem controlled_eq (s : SerialStep L q K d w) :
    controlled (stepP (wK := wK) (k := k) s) (extendOp (stepE s) s.A) =
      extendOp (mainE L K wK w k) (choice fun b : Word (K ⊕ Fin wK) q => s.op fun i => b (Sum.inl i)) := by
  ext u v
  have hu (u : Word (Sp L K wK w k) q) : (fun z => u (mainE L K wK w k z)) =
      Sum.elim (fun x => u (Sum.inl x)) fun b => u (Sum.inr (Sum.inl b)) := by
    funext z; rcases z with x | b <;> rfl
  have hmain (y : Sp L K wK w k) : y ∉ univ.map (mainE L K wK w k) ↔ ∃ z, y = Sum.inr (Sum.inr z) := by
    constructor
    · intro hy
      rcases y with x | (b | z)
      · exact absurd (mem_map_of_mem _ (mem_univ (Sum.inl x))) hy
      · exact absurd (mem_map_of_mem _ (mem_univ (Sum.inr b))) hy
      · exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩ hy
      obtain ⟨a, -, ha⟩ := mem_map.mp hy
      rcases a with x | b <;> cases ha
  rw [extendOp_apply, hu u, hu v, choice_elim]
  by_cases hP : stepP s u
  · have hP' : s.P fun i => u (Sum.inr (Sum.inl (Sum.inl i))) := hP
    rw [controlled_of_pos hP, SerialStep.op]
    beta_reduce
    rw [if_pos hP', extendOp_apply, extendOp_apply, ← ite_and, ← ite_and]
    refine WordPhase.ite_congr' ⟨fun H => ⟨⟨fun y hy => ?_, funext fun b => ?_⟩, fun x hx => ?_⟩,
      fun H y hy => ?_⟩ rfl rfl
    · obtain ⟨z, rfl⟩ := (hmain y).mp hy
      exact H _ fun h => by obtain ⟨a, -, ha⟩ := mem_map.mp h; cases ha
    · exact H _ fun h => by obtain ⟨a, -, ha⟩ := mem_map.mp h; cases ha
    · exact H _ fun h => by
        obtain ⟨a, -, ha⟩ := mem_map.mp h
        exact hx (mem_map.mpr ⟨a, mem_univ _, Sum.inl_injective ha⟩)
    · rcases y with x | (b | z)
      · exact H.2 x fun h => hy (by
          obtain ⟨a, -, ha⟩ := mem_map.mp h
          exact mem_map.mpr ⟨a, mem_univ _, by rw [← ha]; rfl⟩)
      · exact congrFun H.1.2 b
      · exact H.1.1 _ ((hmain _).mpr ⟨z, rfl⟩)
  · have hP' : ¬ s.P fun i => u (Sum.inr (Sum.inl (Sum.inl i))) := hP
    rw [controlled_of_neg hP, SerialStep.op]
    beta_reduce
    rw [if_neg hP', one_apply, one_apply, ← ite_and, ← ite_and]
    refine WordPhase.ite_congr' ⟨fun H => ⟨⟨fun y _ => by rw [H], by rw [H]⟩, by rw [H]⟩, fun H => ?_⟩ rfl rfl
    funext y
    rcases y with x | (b | z)
    · exact congrFun H.2 x
    · exact congrFun H.1.2 b
    · exact H.1.1 _ ((hmain _).mpr ⟨z, rfl⟩)

end Steps

/-! ### The invariant: data only in the regions of the active steps -/

section Good
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} [Fintype K] [DecidableEq K] {wK w k d : ℕ}

/-- The letters on the torus differ from zero only at sites that the active steps of the key may change. -/
def GoodWord (l : List (SerialStep L q K d w)) (u : Word (Sp L K wK w k) q) : Prop :=
  ∀ x, u (Sum.inl x) ≠ 0 → x ∈ touch l (keyOf u)

/-- All words of the vector are good. -/
def Good (l : List (SerialStep L q K d w)) (Ψ : Word (Sp L K wK w k) q → ℂ) : Prop :=
  ∀ u, Ψ u ≠ 0 → GoodWord l u

theorem keyE_notMem_stepSet (s : SerialStep L q K d w) (i : K) :
    keyE L K wK w k i ∉ univ.map (stepE s) ∪ wo L K wK w k := by
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨a, -, ha⟩ := mem_map.mp h
    cases ha
  · obtain ⟨a, -, ha⟩ := mem_map.mp h
    cases ha

theorem good_stepCirc {l : List (SerialStep L q K d w)} {s : SerialStep L q K d w} (hs : s ∈ l)
    {Ψ : Word (Sp L K wK w k) q → ℂ} (h : Good l Ψ) : Good l (stepCirc s *ᵥ Ψ) := by
  intro u' hu'
  rw [mulVec, dotProduct] at hu'
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero hu'
  have hG : stepCirc (wK := wK) (k := k) s u' u ≠ 0 := left_ne_zero_of_mul hu
  have hΨ : Ψ u ≠ 0 := right_ne_zero_of_mul hu
  rcases (stepCirc_spec s).2.2 u u' hG with ⟨hP, hag⟩ | rfl
  · have hkey : keyOf u' = keyOf u := funext fun i => hag _ (keyE_notMem_stepSet s i)
    intro x hx
    rw [hkey]
    by_cases hxs : Sum.inl x ∈ univ.map (stepE s) ∪ wo L K wK w k
    · rcases mem_union.mp hxs with h' | h'
      · obtain ⟨y, -, hy⟩ := mem_map.mp h'
        exact mem_touch.mpr ⟨s, hs, hP, y, Sum.inl_injective hy⟩
      · obtain ⟨a, -, ha⟩ := mem_map.mp h'
        cases ha
    · rw [hag _ hxs] at hx
      exact h u hΨ x hx
  · exact h u' hΨ

/-- Operators on the work and the flags keep the invariant. -/
theorem good_of_supportedOn {l : List (SerialStep L q K d w)} {Z : Finset (Sp L K wK w k)}
    {G : Op (Sp L K wK w k) q} (hG : SupportedOn Z G) (hZ : ∀ y ∈ Z, ∃ z, y = Sum.inr (Sum.inr z))
    {Ψ : Word (Sp L K wK w k) q → ℂ} (h : Good l Ψ) : Good l (G *ᵥ Ψ) := by
  intro u' hu'
  obtain ⟨u, hΨ, hag⟩ := exists_of_mulVec_ne_zero hG hu'
  have hoff : ∀ y, (∀ z, y ≠ Sum.inr (Sum.inr z)) → u' y = u y := fun y hy =>
    hag y fun hm => by
      obtain ⟨z, hz⟩ := hZ y hm
      exact hy z hz
  have hkey : keyOf u' = keyOf u := funext fun i => hoff _ fun z h => by cases h
  intro x hx
  rw [hkey]
  rw [hoff _ fun z h => by cases h] at hx
  exact h u hΨ x hx

/-- Good vectors have low weight in every box. -/
theorem Good.lowWeight {l : List (SerialStep L q K d w)} {θ : ℝ} (htouch : ∀ κ, (#(touch l κ) : ℝ) ≤ θ)
    (B : Finset (Site L)) {Ψ : Word (Sp L K wK w k) q → ℂ} (h : Good l Ψ) : LowWeight B θ Ψ := by
  intro u hu
  refine le_trans ?_ (htouch (keyOf u))
  exact_mod_cast card_le_card fun x hx => h u hu x (mem_filter.mp hx).2

end Good

/-! ### The tests and the abstract executor -/

section Exec
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} [Fintype K] [DecidableEq K] {wK w k d : ℕ}

theorem exists_testCirc (hq : 2 ≤ q) {j : ℕ} (hj : j < k) : ∃ T : Op (Sp L K wK w k) q,
    FreeDepthOn (insert (flagE L K wK w k j) (flagSet (wo L K wK w k) (flagE L K wK w k) j))
      (2 * #(flagSet (wo L K wK w k) (flagE L K wK w k) j) ^ 2 + 2) T ∧
    letterProj {flagE L K wK w k j} 0 * T * letterProj {flagE L K wK w k j} 0 =
      letterProj (flagSet (wo L K wK w k) (flagE L K wK w k) j) 0 * letterProj {flagE L K wK w k j} 0 :=
  exists_test hq (flagE_notMem hj)

open Classical in
/-- The test of the level `j` of the tree. -/
def testCirc (hq : 2 ≤ q) (j : ℕ) : Op (Sp L K wK w k) q :=
  if h : j < k then Classical.choose (exists_testCirc (L := L) (K := K) (wK := wK) (w := w) hq h) else 1

theorem testCirc_spec (hq : 2 ≤ q) {j : ℕ} (hj : j < k) :
    FreeDepthOn (insert (flagE L K wK w k j) (flagSet (wo L K wK w k) (flagE L K wK w k) j))
      (2 * #(flagSet (wo L K wK w k) (flagE L K wK w k) j) ^ 2 + 2) (testCirc (L := L) (K := K) hq j) ∧
    letterProj {flagE L K wK w k j} 0 * testCirc hq j * letterProj {flagE L K wK w k j} 0 =
      letterProj (flagSet (wo L K wK w k) (flagE L K wK w k) j) 0 * letterProj {flagE L K wK w k j} 0 := by
  rw [testCirc, dif_pos hj]
  exact Classical.choose_spec (exists_testCirc hq hj)

/-- The product of the matrix elements of the steps is one family chosen by the key. -/
theorem prod_controlled_eq (l : List (SerialStep L q K d w)) :
    (l.map fun s => controlled (stepP (wK := wK) (k := k) s) (extendOp (stepE s) s.A)).prod =
      extendOp (mainE L K wK w k)
        (choice fun b : Word (K ⊕ Fin wK) q => (l.map fun s => s.op fun i => b (Sum.inl i)).prod) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [choice_one, map_one]
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, ih, controlled_eq, ← map_mul, choice_mul]
    rfl

/-- **The abstract executor**: the preparation of the key, the tree of the steps, and the inverse preparation. -/
def absCirc (hq : 2 ≤ q) (P : Op (K ⊕ Fin wK) q) (l : List (SerialStep L q K d w)) : Op (Sp L K wK w k) q :=
  (extendOp (prepE L K wK w k) P)ᴴ * reuseTree (testCirc hq) stepCirc k l * extendOp (prepE L K wK w k) P

/-- The matrix element of the abstract executor between blank registers is the operator of the program. -/
theorem absCirc_element (hq : 2 ≤ q) {P : Op (K ⊕ Fin wK) q} {p : Word K q → ℝ}
    (hp : ∀ κ, p κ = ∑ g : Word (Fin wK) q, ‖P (Sum.elim κ g) 0‖ ^ 2) {l : List (SerialStep L q K d w)}
    (hl : l.length ≤ 2 ^ k) :
    letterProj (univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k)) 0 * absCirc hq P l *
        letterProj (univ.map Function.Embedding.inr) 0 =
      extendOp Function.Embedding.inl (serialOp p l) * letterProj (univ.map Function.Embedding.inr) 0 := by
  set Q₁ := letterProj (univ.map (prepE L K wK w k)) (0 : Word (Sp L K wK w k) q) with hQ₁
  set Q₂ := letterProj (flagSet (wo L K wK w k) (flagE L K wK w k) k) (0 : Word (Sp L K wK w k) q) with hQ₂
  set Pk := extendOp (prepE L K wK w k) P with hPk
  set F : Word (K ⊕ Fin wK) q → Op (Site L) q := fun b => (l.map fun s => s.op fun i => b (Sum.inl i)).prod
    with hF
  -- (i) the registers are the key block, the work and the flags
  have hR : univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k) =
      univ.map (prepE L K wK w k) ∪ flagSet (wo L K wK w k) (flagE L K wK w k) k := by
    ext y
    constructor
    · intro hy
      obtain ⟨r, -, rfl⟩ := mem_map.mp hy
      rcases r with b | (j | j)
      · exact mem_union_left _ (mem_map_of_mem _ (mem_univ b))
      · exact mem_union_right _ (mem_union_left _ (mem_map_of_mem _ (mem_univ j)))
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨j, mem_range.mpr j.2, ?_⟩))
        rw [flagE_of_lt j.2]
        rfl
    · intro hy
      rcases mem_union.mp hy with h | h
      · obtain ⟨b, -, rfl⟩ := mem_map.mp h
        exact mem_map_of_mem _ (mem_univ _)
      · obtain ⟨z, -, rfl⟩ := mem_map.mp (flagSet_subset (le_refl k) h)
        exact mem_map_of_mem _ (mem_univ _)
  have hQ : letterProj (univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k)) 0 = Q₁ * Q₂ := by
    rw [hR, ExecGeometry.letterProj_union]
  -- (ii) the tree
  have hflag : ∀ y ∈ flagSet (wo L K wK w k) (flagE L K wK w k) k, ∃ z, y = Sum.inr (Sum.inr z) := fun y hy => by
    obtain ⟨z, -, rfl⟩ := mem_map.mp (flagSet_subset (le_refl k) hy)
    exact ⟨z, rfl⟩
  have hstepSet : ∀ s : SerialStep L q K d w, ∀ y ∈ stepSet (wK := wK) (k := k) s,
      ∀ z, y ≠ Sum.inr (Sum.inr (Sum.inr z)) := fun s y hy z h => by
    subst h
    rcases mem_union.mp hy with h | h
    · obtain ⟨i, -, hi⟩ := mem_map.mp h
      cases hi
    · rcases mem_union.mp h with h | h
      · obtain ⟨x, -, hx⟩ := mem_map.mp h
        cases hx
      · obtain ⟨j, -, hj⟩ := mem_map.mp h
        cases hj
  have htree := reuseTree_element (T := testCirc (L := L) (K := K) (wK := wK) (w := w) (k := k) hq)
    (s := stepCirc) (C := fun s => controlled (stepP s) (extendOp (stepE s) s.A)) (Wo := wo L K wK w k)
    (fl := flagE L K wK w k) k (fun j hj => flagE_notMem hj)
    (fun j hj => ⟨(testCirc_spec hq hj).1.supportedOn, (testCirc_spec hq hj).2⟩) hl
    (fun s _ => (stepCirc_spec s).1.supportedOn.mono fun y hy => mem_compl.mpr fun hy' => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy'
      rw [flagE_of_lt (mem_range.mp hj)] at hy
      exact hstepSet s _ hy _ rfl)
    (fun s _ => (controlled_supportedOn (readsOn_stepP s)
      (supportedOn_extendOp (stepE s) (SupportedOn.univ s.A))).mono fun y hy => mem_compl.mpr fun hy' => by
        obtain ⟨z, rfl⟩ := hflag y hy'
        rcases mem_union.mp hy with h | h
        · obtain ⟨i, -, hi⟩ := mem_map.mp h
          cases hi
        · obtain ⟨x, -, hx⟩ := mem_map.mp h
          cases hx)
    fun s _ => (stepCirc_spec s).2.1
  -- (iii) the product of the matrix elements is a family chosen by the key
  have hC := prod_controlled_eq (wK := wK) (k := k) l
  rw [hC] at htree
  -- (iv) the average over the key
  have he1 : (Function.Embedding.inr.trans (mainE L K wK w k) : K ⊕ Fin wK ↪ Sp L K wK w k) =
      prepE L K wK w k := by ext b; rfl
  have he2 : (Function.Embedding.inl.trans (mainE L K wK w k) : Site L ↪ Sp L K wK w k) =
      Function.Embedding.inl := by ext x; rfl
  have hsel := ExecGeometry.select_element (mainE L K wK w k) (S := choice F) (U := F)
    (fun b => choice_mul_addWord F b) P
  rw [he1, he2] at hsel
  have hsum : ∑ b, (star (P b 0) * P b 0) • F b = serialOp p l := by
    rw [serialOp, KeyPreparation.sum_word]
    refine sum_congr rfl fun κ _ => ?_
    have hFκ : ∀ g : Word (Fin wK) q, F (Sum.elim κ g) = (l.map fun s => s.op κ).prod := fun g => rfl
    simp only [hFκ]
    rw [← sum_smul, hp κ, Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun g _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [hsum] at hsel
  -- (v) the commutations
  have hd₁ : Disjoint (univ.map (prepE L K wK w k)) (flagSet (wo L K wK w k) (flagE L K wK w k) k) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨b, -, rfl⟩ := mem_map.mp hy
    obtain ⟨z, hz⟩ := hflag _ hy'
    cases hz
  have hPkQ₂ : Pk * Q₂ = Q₂ * Pk :=
    ((supportedOn_extendOp _ (SupportedOn.univ P)).mul_comm (FreeCircuits.supportedOn_letterProj _ 0) hd₁)
  have hPkQ₂' : Pkᴴ * Q₂ = Q₂ * Pkᴴ :=
    ((supportedOn_extendOp _ (SupportedOn.univ P)).conjTranspose.mul_comm
      (FreeCircuits.supportedOn_letterProj _ 0) hd₁)
  have hQ₁Q₂ : Q₁ * Q₂ = Q₂ * Q₁ := by
    rw [hQ₁, hQ₂, ← ExecGeometry.letterProj_union, ← ExecGeometry.letterProj_union, union_comm]
  rw [hQ, absCirc]
  rw [← hPk]
  generalize reuseTree (testCirc hq) stepCirc k l = T at htree
  generalize extendOp (mainE L K wK w k) (choice F) = Cp at htree hsel
  have h1 : ∀ X, Q₂ * (Pkᴴ * X) = Pkᴴ * (Q₂ * X) := fun X => by
    rw [← Matrix.mul_assoc, ← hPkQ₂', Matrix.mul_assoc]
  have h2 : ∀ X, Pk * (Q₂ * X) = Q₂ * (Pk * X) := fun X => by
    rw [← Matrix.mul_assoc, hPkQ₂, Matrix.mul_assoc]
  have h3 : ∀ X, Q₂ * (T * (Q₂ * X)) = Cp * (Q₂ * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, htree, Matrix.mul_assoc]
  have h4 : ∀ X, Q₁ * (Pkᴴ * (Cp * (Pk * (Q₁ * X)))) = extendOp Function.Embedding.inl (serialOp p l) * (Q₁ * X) :=
    fun X => by
      have := congrArg (· * X) hsel
      simp only [Matrix.mul_assoc] at this
      exact this
  simp only [Matrix.mul_assoc]
  conv_lhs => rw [h1, hQ₁Q₂, h2, h3, ← h2 Q₁, ← hQ₁Q₂, h4]

end Exec

/-! ### The executor on the torus -/

section Torus
variable {L q : ℕ} [NeZero L] [NeZero q] {K : Type} [Fintype K] [DecidableEq K] {wK w k d : ℕ}

/-- **The steps on the torus**, in the mode A if the region avoids the box `B₂`, and in the mode B otherwise. -/
theorem impl_stepCirc {F : Frame L q ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k))} {l : List (SerialStep L q K d w)}
    {s : SerialStep L q K d w} (hs : s ∈ l) {σ r D : ℕ} (hX : Fintype.card s.X ≤ σ) (hr : #s.reads ≤ r)
    (hz : ∃ z, ∀ y, Site.dist z (s.e y) ≤ D) (hfar : ∀ x ∈ F.B₁, ∀ y ∈ F.B₂, 2 * D < Site.dist x y)
    (htouch : ∀ κ, (#(touch l κ) : ℝ) ≤ F.θ) :
    F.Impl (Good l) (d * ((σ + w + 1) * synthDepth q (r + 2)) * (8 * L + 2) + 2 * (2 * F.c + 3 * L))
      (stepCirc (wK := wK) (k := k) s) := by
  have hd : d * ((Fintype.card s.X + w + 1) * synthDepth q (#s.reads + 2)) ≤
      d * ((σ + w + 1) * synthDepth q (r + 2)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (synthDepth_mono (by omega)))
  have hG := (stepCirc_spec (wK := wK) (k := k) s).1.mono_depth hd
  -- the region in the abstract spins
  have hreg : ∀ (B : Finset (Site L)), Disjoint (univ.map s.e) B →
      Disjoint (stepSet (wK := wK) (k := k) s) (B.map Function.Embedding.inl) := fun B hB => by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy'
    rcases mem_union.mp hy with h | h
    · obtain ⟨i, -, hi⟩ := mem_map.mp h
      cases hi
    · rcases mem_union.mp h with h | h
      · obtain ⟨a, -, ha⟩ := mem_map.mp h
        have hax : s.e a = x := Sum.inl_injective ha
        exact disjoint_left.mp hB (mem_map_of_mem _ (mem_univ a)) (hax ▸ hx)
      · obtain ⟨j, -, hj⟩ := mem_map.mp h
        cases hj
  by_cases hB₂ : Disjoint (univ.map s.e) F.B₂
  · exact (F.implA (Good l) hG (hreg _ hB₂)).mono (by omega) fun _ h => h
  · have hB₁ : Disjoint (univ.map s.e) F.B₁ := by
      rw [not_disjoint_iff] at hB₂
      obtain ⟨x₂, hx₂, hx₂B⟩ := hB₂
      rw [disjoint_left]
      intro x₁ hx₁ hx₁B
      obtain ⟨z, hz⟩ := hz
      obtain ⟨a₁, -, rfl⟩ := mem_map.mp hx₁
      obtain ⟨a₂, -, rfl⟩ := mem_map.mp hx₂
      have h1 := hfar _ hx₁B _ hx₂B
      have h2 := Site.dist_triangle (s.e a₁) z (s.e a₂)
      rw [Site.dist_comm (s.e a₁) z] at h2
      have h3 := hz a₁
      have h4 := hz a₂
      omega
    refine F.implB hG (hreg _ hB₁) fun Ψ hΨ => ⟨⟨hΨ.lowWeight htouch _, hΨ.lowWeight htouch _⟩, ?_⟩
    have h := good_stepCirc hs hΨ
    exact ⟨h.lowWeight htouch _, h.lowWeight htouch _⟩

/-- Operators on the registers only avoid both boxes. -/
theorem disjoint_regs {Z : Finset (Sp L K wK w k)} (hZ : ∀ y ∈ Z, ∃ z, y = Sum.inr z) (B : Finset (Site L)) :
    Disjoint Z (B.map Function.Embedding.inl) := by
  rw [disjoint_left]
  intro y hy hy'
  obtain ⟨z, rfl⟩ := hZ y hy
  obtain ⟨x, -, hx⟩ := mem_map.mp hy'
  cases hx

/-- **The tests on the torus**, in the mode A. -/
theorem impl_testCirc (hq : 2 ≤ q) {F : Frame L q ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k))}
    {l : List (SerialStep L q K d w)} {j : ℕ} (hj : j < k) :
    F.Impl (Good l) ((2 * (w + k) ^ 2 + 2) * (8 * L + 2))
        (testCirc (L := L) (K := K) (wK := wK) (w := w) (k := k) hq j) ∧
      ∀ Ψ, Good l Ψ → Good l (testCirc (L := L) (K := K) (wK := wK) (w := w) (k := k) hq j *ᵥ Ψ) := by
  obtain ⟨hT, -⟩ := testCirc_spec (L := L) (K := K) (wK := wK) (w := w) hq hj
  have hsub : ∀ y ∈ insert (flagE L K wK w k j) (flagSet (wo L K wK w k) (flagE L K wK w k) j),
      ∃ z, y = Sum.inr (Sum.inr z) := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨Sum.inr ⟨j, hj⟩, flagE_of_lt hj⟩
    · obtain ⟨z, -, rfl⟩ := mem_map.mp (flagSet_subset hj.le hy)
      exact ⟨z, rfl⟩
  have hd : 2 * #(flagSet (wo L K wK w k) (flagE L K wK w k) j) ^ 2 + 2 ≤ 2 * (w + k) ^ 2 + 2 := by
    have := card_flagSet_le (L := L) (K := K) (wK := wK) (w := w) (k := k) j
    have h2 : #(flagSet (wo L K wK w k) (flagE L K wK w k) j) ≤ w + k := by omega
    have := Nat.pow_le_pow_left h2 2
    omega
  refine ⟨F.implA (Good l) (hT.mono_depth hd) (disjoint_regs (fun y hy => ?_) _), fun Ψ h =>
    good_of_supportedOn hT.supportedOn hsub h⟩
  obtain ⟨z, rfl⟩ := hsub y hy
  exact ⟨_, rfl⟩

/-- **The preparation of the key on the torus**, in the mode A. -/
theorem impl_prep {F : Frame L q ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k))} {P : Op (K ⊕ Fin wK) q} {dK : ℕ}
    (hP : FreeDepth dK P) (Good' : (Word (Sp L K wK w k) q → ℂ) → Prop) :
    F.Impl Good' (dK * (8 * L + 2)) (extendOp (prepE L K wK w k) P) ∧
      F.Impl Good' (dK * (8 * L + 2)) (extendOp (prepE L K wK w k) P)ᴴ := by
  have h1 := hP.extend (prepE L K wK w k)
  have hZ : ∀ y ∈ univ.map (prepE L K wK w k), ∃ z, y = Sum.inr z := fun y hy => by
    obtain ⟨b, -, rfl⟩ := mem_map.mp hy
    exact ⟨_, rfl⟩
  refine ⟨F.implA Good' h1 (disjoint_regs hZ _), ?_⟩
  have h2 := h1.conjTranspose
  rw [← extendOp_star] at h2
  rw [← extendOp_star]
  exact F.implA Good' h2 (disjoint_regs hZ _)

/-- The prepared key leaves the torus blank. -/
theorem good_prep {l : List (SerialStep L q K d w)} (P : Op (K ⊕ Fin wK) q) :
    Good l (extendOp (prepE L K wK w k) P *ᵥ Pi.single 0 1) := by
  intro u hu x hx
  obtain ⟨u', hu', hag⟩ := exists_of_mulVec_ne_zero (supportedOn_extendOp (prepE L K wK w k) (SupportedOn.univ P)) hu
  have hu'0 : u' = 0 := by
    by_contra h
    exact hu' (by rw [Pi.single_apply, if_neg h])
  exfalso
  apply hx
  have hnot : Sum.inl x ∉ univ.map (prepE L K wK w k) := fun h => by
    obtain ⟨b, -, hb⟩ := mem_map.mp h
    cases hb
  rw [hag (Sum.inl x) hnot, hu'0]
  rfl

/-- The depth of the executor. -/
def serialDepth (q L c dK d w r σ k : ℕ) : ℕ :=
  2 * (dK * (8 * L + 2)) + (2 ^ k * (d * ((σ + w + 1) * synthDepth q (r + 2)) * (8 * L + 2) +
    2 * (2 * c + 3 * L)) + (2 ^ k - 1) * ((2 * (w + k) ^ 2 + 2) * (8 * L + 2)))

/-- **The executor for a given frame.** -/
theorem exec_of_frame (hq : 2 ≤ q) (F : Frame L q ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k))) {dK σ r D : ℕ}
    {p : Word K q → ℝ} {l : List (SerialStep L q K d w)} (hp : KeyLaw dK wK p) (hl : l.length ≤ 2 ^ k)
    (hsteps : ∀ s ∈ l, #s.reads ≤ r ∧ Fintype.card s.X ≤ σ ∧ ∃ z, ∀ y, Site.dist z (s.e y) ≤ D)
    (hfar : ∀ x ∈ F.B₁, ∀ y ∈ F.B₂, 2 * D < Site.dist x y)
    (htouch : ∀ κ, (#(touch l κ) : ℝ) ≤ F.θ) (hθ : 0 ≤ F.θ) :
    ∃ W : Op (Site L) q, HasDepth (serialDepth q L F.c dK d w r σ k) W ∧
      letterProj F.Y₂ 0 *ᵥ (W *ᵥ (F.C₂ *ᵥ Pi.single 0 1)) = F.C₂ *ᵥ (serialOp p l *ᵥ Pi.single 0 1) := by
  obtain ⟨P, hP, hpP⟩ := hp
  set e₀ : Word (Site L) q → ℂ := Pi.single 0 1 with he₀
  set e₀' : Word (Sp L K wK w k) q → ℂ := Pi.single 0 1 with he₀'
  have hlift0 : (lift e₀ : Word (Sp L K wK w k) q → ℂ) = e₀' := lift_single_zero
  obtain ⟨⟨W₁, hW₁, hW₁'⟩, ⟨W₃, hW₃, hW₃'⟩⟩ := impl_prep (F := F) hP (fun _ => True)
  obtain ⟨⟨W₂, hW₂, hW₂'⟩, hgood⟩ := Frame.Impl.reuseTree (F := F) (Good := Good l)
    (T := testCirc (L := L) (K := K) (wK := wK) (w := w) (k := k) hq) (s := stepCirc)
    (Ds := d * ((σ + w + 1) * synthDepth q (r + 2)) * (8 * L + 2) + 2 * (2 * F.c + 3 * L))
    (DT := (2 * (w + k) ^ 2 + 2) * (8 * L + 2)) k hl
    (fun s hs => ⟨impl_stepCirc hs (hsteps s hs).2.1 (hsteps s hs).1 (hsteps s hs).2.2 hfar htouch,
      fun Ψ h => good_stepCirc hs h⟩)
    fun j hj => impl_testCirc hq hj
  refine ⟨W₃ * W₂ * W₁, ?_, ?_⟩
  · refine (((depthOn_univ.mpr hW₃).mul (depthOn_univ.mpr hW₂)).mul (depthOn_univ.mpr hW₁)).hasDepth.mono ?_
    unfold serialDepth
    omega
  have hgood0 : Good l (extendOp (prepE L K wK w k) P *ᵥ e₀') := good_prep P
  have hC₂0 : ∀ v, (F.C₂ *ᵥ e₀) v ≠ 0 → ∀ y ∈ F.Y₂, v y = 0 := by
    refine F.clears₂ e₀ fun v hv => ?_
    have hv0 : v = 0 := by
      by_contra h
      exact hv (by rw [he₀, Pi.single_apply, if_neg h])
    subst hv0
    have h0 : ({x ∈ F.B₂ | (0 : Word (Site L) q) x ≠ 0} : Finset (Site L)) = ∅ := by
      ext x; simp
    rw [h0, card_empty, Nat.cast_zero]
    exact hθ
  have henc0 : F.enc e₀' = lift (F.C₂ *ᵥ e₀) := by
    rw [← hlift0]
    exact F.enc_lift hC₂0
  -- the physical circuit acts as the abstract executor
  have hrun : extendOp Function.Embedding.inl (W₃ * W₂ * W₁) *ᵥ F.enc e₀' =
      F.enc (absCirc hq P l *ᵥ e₀') := by
    rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hW₁' e₀' trivial, hW₂' _ hgood0, hW₃' _ trivial,
      absCirc, ← mulVec_mulVec, ← mulVec_mulVec]
  -- the final state has low weight in `B₂`
  have hΦ : LowWeight F.B₂ F.θ (absCirc hq P l *ᵥ e₀') := by
    have h1 := (hgood _ hgood0).lowWeight htouch F.B₂
    have e1 : absCirc hq P l *ᵥ e₀' = (extendOp (prepE L K wK w k) P)ᴴ *ᵥ
        (reuseTree (testCirc hq) stepCirc k l *ᵥ (extendOp (prepE L K wK w k) P *ᵥ e₀')) := by
      rw [absCirc, mulVec_mulVec, mulVec_mulVec]
    rw [e1]
    have hs := (supportedOn_extendOp (prepE L K wK w k) (SupportedOn.univ P)).conjTranspose
    refine h1.mulVec hs (disjoint_regs (fun y hy => ?_) _)
    obtain ⟨b, -, rfl⟩ := mem_map.mp hy
    exact ⟨_, rfl⟩
  -- the selection of blank registers
  have hsel : letterProj (univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k)) 0 *ᵥ
      (absCirc hq P l *ᵥ e₀') = lift (serialOp p l *ᵥ e₀) := by
    have h := absCirc_element (L := L) (k := k) hq hpP hl
    have hQe : letterProj (univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k)) 0 *ᵥ e₀' = e₀' := by
      funext u
      rw [letterProj, mulVec_diagonal]
      by_cases hu : u = 0
      · subst hu
        have h0 : AgreeOn (univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k)) (0 : Word (Sp L K wK w k) q) 0 :=
          fun _ _ => rfl
        rw [if_pos h0, one_mul]
      · rw [he₀', Pi.single_apply, if_neg hu, mul_zero]
    calc letterProj (univ.map (Function.Embedding.inr : _ ↪ Sp L K wK w k)) 0 *ᵥ (absCirc hq P l *ᵥ e₀')
        = (letterProj (univ.map Function.Embedding.inr) 0 * absCirc hq P l *
            letterProj (univ.map Function.Embedding.inr) 0) *ᵥ e₀' := by
          rw [← mulVec_mulVec, hQe, mulVec_mulVec]
      _ = extendOp Function.Embedding.inl (serialOp p l) *ᵥ e₀' := by
          rw [h, ← mulVec_mulVec, hQe]
      _ = lift (serialOp p l *ᵥ e₀) := by rw [← hlift0, extendOp_inl_mulVec_lift]
  have hM : ∀ v, (F.C₂ *ᵥ (serialOp p l *ᵥ e₀)) v ≠ 0 → ∀ y ∈ F.Y₂, v y = 0 :=
    F.clears₂ _ (lowWeight_lift_iff.mp (by rw [← hsel]; exact hΦ.of_letterProj _))
  apply lift_injective (R := (K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k))
  have e2 : (lift (letterProj F.Y₂ 0 *ᵥ ((W₃ * W₂ * W₁) *ᵥ (F.C₂ *ᵥ e₀))) : Word (Sp L K wK w k) q → ℂ) =
      extendOp Function.Embedding.inl (letterProj F.Y₂ 0) *ᵥ
        (extendOp Function.Embedding.inl (W₃ * W₂ * W₁) *ᵥ F.enc e₀') := by
    rw [henc0, extendOp_inl_mulVec_lift, extendOp_inl_mulVec_lift]
  rw [e2, hrun, F.letterProj_enc hΦ, hsel, F.enc_lift hM]

theorem serialDepth_mono_c {q L c c' dK d w r σ k : ℕ} (h : c ≤ c') :
    serialDepth q L c dK d w r σ k ≤ serialDepth q L c' dK d w r σ k := by
  unfold serialDepth
  gcongr

end Torus

end SerialExec

open SerialExec SerialUpdate in
/-- **The serial executor.** There are `κ₀ > 0` and `c₀`, depending only on `q`, with the following property. Let a
serial program on the torus of side `L` have a key with a preparation circuit of depth `dK`, steps with blocks of
depth `d` and `w ≥ 1` work spins that read at most `r` digits of the key, regions of at most `σ` sites within
distance `D` of a centre, and let every key activate steps on at most `κ₀ L²` sites. If `D ≤ κ₀ L` and the
registers fit into `κ₀ L²` sites, then there are a lattice circuit `C` of depth `c₀ L` (Lemma 40 on a box), a
lattice circuit `W` of depth `serialDepth`, and at least `κ₀ L²` sites `Y` with
`letterProj Y 0 (W (C |0⟩)) = C (op |0⟩)`. This is the hypothesis of `CircuitState.update` and
`exists_update_approx` for the vector `|0⟩`. -/
theorem serial_exec (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ (κ₀ : ℝ) (c₀ : ℕ), 0 < κ₀ ∧
    ∀ (L : ℕ) [NeZero L] (K : Type) [Fintype K] [DecidableEq K] (dK wK d w r σ D : ℕ)
      (p : Word K q → ℝ) (l : List (SerialStep L q K d w)), KeyLaw dK wK p → 1 ≤ w →
      (∀ s ∈ l, #s.reads ≤ r ∧ Fintype.card s.X ≤ σ ∧ ∃ z, ∀ y, Site.dist z (s.e y) ≤ D) →
      (∀ κ, (#(touch l κ) : ℝ) ≤ κ₀ * (L : ℝ) ^ 2) → (D : ℝ) ≤ κ₀ * L →
      ((Fintype.card K + wK + w + Nat.clog 2 l.length : ℕ) : ℝ) ≤ κ₀ * (L : ℝ) ^ 2 →
      ∃ (C W : Op (Site L) q) (Y : Finset (Site L)), HasDepth (c₀ * L) C ∧
        HasDepth (serialDepth q L (c₀ * L) dK d w r σ (Nat.clog 2 l.length)) W ∧
        κ₀ * (L : ℝ) ^ 2 ≤ #Y ∧
        letterProj Y 0 *ᵥ (W *ᵥ (C *ᵥ Pi.single 0 1)) = C *ᵥ (serialOp p l *ᵥ Pi.single 0 1) := by
  obtain ⟨α₀, κ₁, hα₀, hκ₁, hbs⟩ := blank_sites_prescribed
  obtain ⟨C₀, hC₀⟩ := hbs q
  set κ₀ : ℝ := min (min (κ₁ / 256) (α₀ / 64)) (1 / 64) with hκ₀
  have hκ₀pos : 0 < κ₀ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  refine ⟨κ₀, C₀, hκ₀pos, fun L _ K _ _ dK wK d w r σ D p l hp hw hsteps htouch hD hreg => ?_⟩
  have hκ₀1 : κ₀ ≤ 1 / 64 := min_le_right _ _
  have hκ₀2 : κ₀ ≤ κ₁ / 256 := (min_le_left _ _).trans (min_le_left _ _)
  have hκ₀3 : κ₀ ≤ α₀ / 64 := (min_le_left _ _).trans (min_le_right _ _)
  set k := Nat.clog 2 l.length with hk
  set nR := Fintype.card K + wK + w + k with hnR
  -- the size of the torus
  have hR1 : (1 : ℝ) ≤ κ₀ * (L : ℝ) ^ 2 := le_trans (by exact_mod_cast (show 1 ≤ nR by omega)) hreg
  have hL64 : (64 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hL8 : 8 ≤ L := by
    by_contra h
    have : (L : ℝ) ≤ 7 := by exact_mod_cast (show L ≤ 7 by omega)
    nlinarith
  set N := L / 4 with hN
  have hN4 : 4 * N ≤ L := Nat.mul_div_le L 4
  have hNL : (L : ℝ) / 8 ≤ N := by
    have h1 : L < 4 * N + 4 := by omega
    have h2 : (L : ℝ) ≤ 4 * N + 3 := by exact_mod_cast (show L ≤ 4 * N + 3 by omega)
    have h3 : (8 : ℝ) ≤ L := by exact_mod_cast hL8
    linarith
  have hNL2 : (L : ℝ) ^ 2 ≤ 64 * (N : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ L / 8 := by positivity
    nlinarith
  have hNle : N ≤ L := by omega
  -- the boxes
  set B₁ : Finset (Site L) := box 0 0 N N with hB₁
  set B₂ : Finset (Site L) := box ((2 * N : ℕ) : ZMod L) ((2 * N : ℕ) : ZMod L) N N with hB₂
  have hfar0 : ∀ x ∈ B₁, ∀ y ∈ B₂, N + 1 ≤ Site.dist x y := fun x hx y hy => dist_boxes hN4 hx hy
  have hdisj : Disjoint B₁ B₂ := by
    rw [disjoint_left]
    intro x hx hx'
    have := hfar0 x hx x hx'
    rw [Site.dist_self] at this
    omega
  -- the registers
  have hcardR : Fintype.card ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k)) = nR := by
    simp only [Fintype.card_sum, Fintype.card_fin, hnR]
    ring
  have hnRreal : (nR : ℝ) ≤ κ₀ * (L : ℝ) ^ 2 := hreg
  have hnR1 : (nR : ℝ) ≤ κ₁ * (N : ℝ) ^ 2 / 4 := by nlinarith
  have hnR2 : nR ≤ N * N := by
    have : (nR : ℝ) ≤ (N : ℝ) * N := by nlinarith
    exact_mod_cast this
  set n₂ := min ⌊κ₁ * (N : ℝ) ^ 2⌋₊ (N * N) with hn₂
  have hκN : 0 ≤ κ₁ * (N : ℝ) ^ 2 := by positivity
  have hnR3 : (nR : ℝ) ≤ κ₁ * (N : ℝ) ^ 2 := by linarith
  have hnRn₂ : nR ≤ n₂ := le_min (Nat.le_floor hnR3) hnR2
  obtain ⟨Y₂, hY₂B, hY₂c⟩ := exists_subset_card_eq (s := B₂) (n := n₂)
    (by rw [hB₂, card_box hNle hNle]; exact min_le_right _ _)
  obtain ⟨g₂⟩ : Nonempty ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k) ↪ Y₂) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, hY₂c, hcardR]; exact hnRn₂)
  obtain ⟨g₁⟩ : Nonempty ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k) ↪ B₁) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, hB₁, card_box hNle hNle, hcardR]; exact hnR2)
  set f₁ := g₁.trans (Function.Embedding.subtype (· ∈ B₁)) with hf₁
  set f₂ := g₂.trans (Function.Embedding.subtype (· ∈ Y₂)) with hf₂
  set Y₁ := univ.map f₁ with hY₁
  have hY₁B : Y₁ ⊆ B₁ := fun y hy => by
    obtain ⟨r, -, rfl⟩ := mem_map.mp hy
    exact (g₁ r).2
  have hY₁c : (#Y₁ : ℝ) ≤ κ₁ * (N : ℝ) ^ 2 := by
    rw [hY₁, card_map, card_univ, hcardR]
    exact hnR3
  have hY₂c' : (#Y₂ : ℝ) ≤ κ₁ * (N : ℝ) ^ 2 := by
    rw [hY₂c]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  -- the compressions
  obtain ⟨C₁, hC₁, hC₁'⟩ := hC₀ L 0 0 N hNle Y₁ hY₁B hY₁c
  obtain ⟨C₂, hC₂, hC₂'⟩ := hC₀ L _ _ N hNle Y₂ hY₂B hY₂c'
  let F : Frame L q ((K ⊕ Fin wK) ⊕ (Fin w ⊕ Fin k)) :=
    { B₁ := B₁, B₂ := B₂, Y₁ := Y₁, Y₂ := Y₂, f₁ := f₁, f₂ := f₂, C₁ := C₁, C₂ := C₂, c := C₀ * N,
      θ := α₀ * (N : ℝ) ^ 2, mem₁ := fun r => mem_map_of_mem _ (mem_univ r), mem₂ := fun r => (g₂ r).2,
      sub₁ := hY₁B, sub₂ := hY₂B, disj := hdisj, depth₁ := hC₁, depth₂ := hC₂, clears₁ := hC₁',
      clears₂ := hC₂' }
  -- the conditions of the frame
  have h2D : 2 * D ≤ N := by
    have : (2 * D : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  have hfar : ∀ x ∈ F.B₁, ∀ y ∈ F.B₂, 2 * D < Site.dist x y := fun x hx y hy =>
    lt_of_lt_of_le (by omega) (hfar0 x hx y hy)
  have htouch' : ∀ κ, (#(touch l κ) : ℝ) ≤ F.θ := fun κ => by
    refine (htouch κ).trans ?_
    change κ₀ * (L : ℝ) ^ 2 ≤ α₀ * (N : ℝ) ^ 2
    nlinarith
  have hθ : 0 ≤ F.θ := by positivity
  obtain ⟨W, hW, hWe⟩ := exec_of_frame hq F hp (Nat.le_pow_clog (by norm_num) _) hsteps hfar htouch' hθ
  refine ⟨C₂, W, Y₂, ?_, ?_, ?_, hWe⟩
  · exact ((hC₂.mono_region (subset_univ _)).mono_depth (Nat.mul_le_mul_left _ hNle)).hasDepth
  · exact (depthOn_univ.mpr hW).mono_depth (serialDepth_mono_c (Nat.mul_le_mul_left _ hNle)) |>.hasDepth
  · rw [hY₂c, hn₂]
    have h1 : κ₀ * (L : ℝ) ^ 2 ≤ ⌊κ₁ * (N : ℝ) ^ 2⌋₊ := by
      have := Nat.lt_floor_add_one (κ₁ * (N : ℝ) ^ 2)
      nlinarith
    have h2 : κ₀ * (L : ℝ) ^ 2 ≤ ((N * N : ℕ) : ℝ) := by
      push_cast
      nlinarith
    rcases min_choice ⌊κ₁ * (N : ℝ) ^ 2⌋₊ (N * N) with h | h <;> rw [h] <;> assumption

end GibbsDepth
