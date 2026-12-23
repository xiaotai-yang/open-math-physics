import GibbsDepth.KernelPhase
import GibbsDepth.GateBlocks

/-!
# Blocks with separate depth and work

In `KernelPhase.lean` and `GateBlocks.lean` one number `T` bounds the depth, the work and the number of spins
of a block. The framed list also contains gates of the base length `ℓ`, and these are synthesized exactly.
Their blocks have the depth `e^{O(ℓ²)}`, but only one work spin. If one number bounds both, the circuits for
the phases need `e^{O(ℓ²)}` borrowed sites, and they do not fit into tori whose side is only a power of `ℓ`.
This file repeats the construction with a common factor `F` in the depth. The number of borrowed sites is then
polynomial and does not contain `F`.

**Definitions.**
* `SlowBlock F T δ a A`: an operator `A` has a block at the scale `a` with at most `T` work spins and with
  depth at most `F T`, up to the error `δ`.
* `SlowGate F T δ a g`: the changes `g - 1` and `g⁻¹ - 1` have such blocks. For `F = 1` these are `NearBlock`
  and `BlockGate`.

**The factor `F`.** The depths of sums, products, exponentials and amplified blocks are affine functions of
the depth of the given blocks, with nonnegative coefficients. So a factor `F ≥ 1` in the depth of the given
blocks is only a factor `F` in the final depth. All costs are the ones of `KernelPhase.lean`.

**Results.**
* `SlowBlocks.exists_kernel_phase`: phases about kernel projections of rows with slow blocks.
* `SlowBlocks.exists_acting_framed`: the gates of the framed list that act on a row. This is a statement about
  the gates only.
* `SlowBlocks.exists_phaseCircuits_framed_slow`: the circuits for the phases of all sublists of a framed list,
  with `N` borrowed sites and depth `F N (16 Xw + 10)`. The number `N` does not depend on `F`.
* `exists_slowGate_branch`: all gates of the framed list of a branch of the Gibbs state have slow blocks, with
  `F = e^{O((K ℓ)²)}` and with a polynomial `T`. The inputs are those of `exists_blockGate_branch`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
open LocalUpdates LocalProjection WordPhase Blocks GateBlocks Scales LengthSteps

/-! ### Slow blocks -/

section Defs
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- An operator with a block at the scale `a`, up to the error `δ`. The number `T` bounds the work, and the
depth is at most `F T`. For `F = 1` this is `NearBlock`. -/
def SlowBlock (F T : ℕ) (δ a : ℝ) (A : Op V q) : Prop :=
  ∃ B : Op V q, HasBlock (F * T) T a B ∧ ‖B - A‖ ≤ δ

/-- **A small gate with slow blocks.** The changes `g - 1` and `g⁻¹ - 1` have blocks at the scale `a`, as
operators on the spins of `g`, up to the error `δ`. The number `T` bounds the work and the number of spins of
`g`, and the depth is at most `F T`. For `F = 1` this is `BlockGate`. -/
structure SlowGate (F T : ℕ) (δ a : ℝ) (g : Gate V q) : Prop where
  card_le : #g.supp ≤ T
  op : SlowBlock F T δ a (restrict g.supp (g.op - 1))
  inv : SlowBlock F T δ a (restrict g.supp (g.inv - 1))

end Defs

namespace SlowBlock
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {F T T' : ℕ} {δ δ' a : ℝ} {A : Op V q}

theorem of_nearBlock (hF : 1 ≤ F) (h : NearBlock T δ a A) : SlowBlock F T δ a A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono (Nat.le_mul_of_pos_left T hF) le_rfl, h2⟩

theorem mono (h : SlowBlock F T δ a A) (hT : T ≤ T') (hδ : δ ≤ δ') : SlowBlock F T' δ' a A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono (Nat.mul_le_mul_left F hT) hT, h2.trans hδ⟩

/-- **Exact synthesis** on few spins needs only one work spin. -/
theorem of_norm_le (hq : 2 ≤ q) (S : Finset V) (hF : synthDepth q (#S + 1) ≤ F) (hT : 1 ≤ T) (ha : 0 < a)
    (hA : ‖A‖ ≤ a) : SlowBlock F T 0 a (restrict S A) := by
  have h := HasBlock.of_norm_le hq (SupportedOn.univ (restrict S A)) ha ((norm_restrict_le S A).trans hA)
  rw [card_univ, Fintype.card_coe] at h
  exact ⟨_, h.mono (hF.trans (Nat.le_mul_of_pos_right F hT)) hT, by simp⟩

theorem mono_region {S S' : Finset V} (h : SlowBlock F T δ a (restrict S A)) (hS : S ⊆ S')
    (hA : SupportedOn S A) : SlowBlock F T δ a (restrict S' A) := by
  obtain ⟨B, h₁, h₂⟩ := h
  rw [restrict_of_subset hS hA]
  refine ⟨extendOp (incl hS) B, h₁.extend _, ?_⟩
  rw [← map_sub, norm_extendOp]
  exact h₂

/-- **Conjugation by circuits** costs their depths, but no work. -/
theorem circuit_mul_mul (h : SlowBlock F T δ a A) {U U' : Op V q} {d : ℕ} (hU : FreeDepth (d * F) U)
    (hU' : FreeDepth (d * F) U') : SlowBlock F (T + 2 * d) δ a (U * A * U') := by
  obtain ⟨B, h₁, h₂⟩ := h
  refine ⟨U * B * U', ((h₁.circuit_mul hU).mul_circuit hU').mono (le_of_eq (by ring))
    (Nat.le_add_right _ _), ?_⟩
  have e : U * B * U' - U * A * U' = U * (B - A) * U' := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  have n₁ := norm_unitary_le_one hU.unitary
  have n₂ := norm_unitary_le_one hU'.unitary
  calc ‖U * (B - A) * U'‖ ≤ ‖U‖ * ‖B - A‖ * ‖U'‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖B - A‖ * 1 := by gcongr
    _ ≤ δ := by rw [one_mul, mul_one]; exact h₂

end SlowBlock

namespace SlowGate

section General
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {F T T' m : ℕ} {δ δ' a : ℝ}
  {g : Gate V q} {us : List (Gate V q)}

theorem of_blockGate (hF : 1 ≤ F) (h : BlockGate T δ a g) : SlowGate F T δ a g :=
  ⟨h.card_le, .of_nearBlock hF h.op, .of_nearBlock hF h.inv⟩

theorem mono (h : SlowGate F T δ a g) (hT : T ≤ T') (hδ : δ ≤ δ') : SlowGate F T' δ' a g :=
  ⟨h.card_le.trans hT, h.op.mono hT hδ, h.inv.mono hT hδ⟩

/-- **Exact synthesis.** A small gate on at most `m` spins has exact blocks with one work spin. -/
theorem of_size_le (hq : 2 ≤ q) (hm : #g.supp ≤ m) (hF : synthDepth q (m + 1) ≤ F) (ha : 0 < a)
    (h : g.size ≤ a) : SlowGate F (m + 1) 0 a g := by
  have h₁ := norm_nonneg (g.op - 1)
  have h₂ := norm_nonneg (g.inv - 1)
  rw [Gate.size] at h
  have h₃ := (synthDepth_mono (q := q) (Nat.succ_le_succ hm)).trans hF
  exact ⟨hm.trans (Nat.le_succ m), .of_norm_le hq _ h₃ (Nat.succ_pos m) ha (by linarith),
    .of_norm_le hq _ h₃ (Nat.succ_pos m) ha (by linarith)⟩

/-- **Conjugation by unitary gates.** The gates in the cone are synthesized exactly. This costs depth, but no
work. The scale and the error do not change. -/
theorem conj_of_isUnitary (h : SlowGate F T δ a g) (hU : ∀ g' ∈ us, g'.IsUnitary)
    (hm : ∀ g' ∈ hit us g.supp, #g'.supp ≤ m) (hF : synthDepth q m ≤ F)
    (hT : T + 2 * (hit us g.supp).length ≤ T') (hc : #(cone us g.supp) ≤ T') :
    SlowGate F T' δ a (Gate.conj us g) := by
  obtain ⟨c₁, c₂⟩ := freeDepth_restrict_gprod (S := cone us g.supp) (m := m) (l := hit us g.supp)
    fun g' hg' => ⟨supp_subset_cone hg', hm g' hg', hU g' ((hit_sublist us _).subset hg')⟩
  have hF' := Nat.mul_le_mul_left (hit us g.supp).length hF
  have s₁ : SupportedOn (cone us g.supp) (ginv (hit us g.supp)) :=
    supportedOn_ginv fun g' hg' => supp_subset_cone hg'
  have key : ∀ {A : Op V q}, SupportedOn g.supp A → SlowBlock F T δ a (restrict g.supp A) →
      SlowBlock F T' δ a (restrict (cone us g.supp) (ginv us * A * gprod us)) := fun {A} hA h₁ => by
    rw [conj_eq_hit us hA, restrict_mul_left (s₁.mul (hA.mono (subset_cone us _))), restrict_mul_left s₁]
    exact ((h₁.mono_region (subset_cone us _) hA).circuit_mul_mul (c₂.mono_depth hF')
      (c₁.mono_depth hF')).mono hT le_rfl
  refine ⟨hc, ?_, ?_⟩
  · rw [Gate.conj_op_sub_one]
    exact key (g.supp_op.sub (SupportedOn.one _)) h.op
  · rw [Gate.conj_inv_sub_one]
    exact key (g.supp_inv.sub (SupportedOn.one _)) h.inv

end General

end SlowGate

namespace SlowBlocks

/-! ### The rules with a common factor in the depth -/

section Depths
variable {F : ℕ}

theorem add_mul_le (hF : 1 ≤ F) (a b D : ℕ) : a + F * D * b ≤ F * (a + D * b) := by
  rw [mul_add, mul_assoc]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left a hF) _

theorem sumDepth_mul_le (hF : 1 ≤ F) (q m s D : ℕ) : sumDepth q m s (F * D) ≤ F * sumDepth q m s D :=
  add_mul_le hF _ _ _

theorem prodDepth_mul_le (hF : 1 ≤ F) (w k D : ℕ) : prodDepth w k (F * D) ≤ F * prodDepth w k D := by
  unfold prodDepth
  generalize (2 ^ k - 1) * (2 * (w + k) ^ 2 + 2) = X
  rw [mul_add]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hF) _

theorem amplifyDepth_mul_le (hF : 1 ≤ F) (α : ℝ) (d g : ℕ) :
    amplifyDepth α (F * d) g ≤ F * amplifyDepth α d g := by
  unfold amplifyDepth
  have h1 : F * d + 1 ≤ F * (d + 1) := by rw [mul_add, mul_one]; omega
  calc (2 * ⌈α⌉₊ + 1) * (F * d + 1) + 2 * ⌈α⌉₊ * g + 1
      ≤ (2 * ⌈α⌉₊ + 1) * (F * (d + 1)) + F * (2 * ⌈α⌉₊ * g) + F * 1 := by
        refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.le_mul_of_pos_left _ hF)) ?_
        omega
    _ = _ := by ring

theorem sumDepth_mono {q m s s' D D' : ℕ} (hs : s ≤ s') (hD : D ≤ D') :
    sumDepth q m s D ≤ sumDepth q m s' D' := by
  unfold sumDepth
  gcongr

theorem amplifyDepth_mono {α : ℝ} {d d' g : ℕ} (hd : d ≤ d') : amplifyDepth α d g ≤ amplifyDepth α d' g := by
  unfold amplifyDepth
  gcongr

end Depths

/-- **Sums of slow blocks.** This is `HasBlock.sum_poly` with a common factor in the depth. -/
theorem sum_slow (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
    (ι : Type) [Fintype ι] (F : ℕ) (T : ι → ℕ) (β : ι → ℝ) (B : ι → Op V q) (c : ι → ℂ) (α : ℝ), 1 ≤ F →
    (∀ i, HasBlock (F * T i) (T i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
    HasBlock (F * (C * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ K))
      (C * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ K) α (∑ i, c i • B i) := by
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have key : PolyBound s fun p =>
      sumDepth q (indexSize p.2.1) (p.1 + p.2.2) p.2.2 + (p.2.2 + indexSize p.2.1) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    exact (h2.sumDepth q (h1.add h3) h3).add (h3.add h2.indexSize)
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun V _ _ ι _ F T β B c α hF h hα hc => ?_⟩
  have hk := key (Fintype.card V, Fintype.card ι, ∑ i, T i)
  have h1 := HasBlock.sum hq (w := ∑ i, T i) (fun i => (h i).mono le_rfl
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))) (c := c) hα hc
    (m := indexSize (Fintype.card ι)) (indexSize_spec _)
  rw [← mul_sum] at h1
  refine h1.mono ((sumDepth_mul_le hF _ _ _ _).trans (Nat.mul_le_mul_left F ?_))
    ((Nat.le_add_left _ _).trans hk)
  exact (Nat.le_add_right _ _).trans hk

/-- **Hamiltonian simulation with slow blocks.** This is `HasBlock.evolution_poly` with a common factor in the
depth. -/
theorem evolution_slow (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type) [Fintype V]
    [DecidableEq V] (F T : ℕ) (α : ℝ) (A : Op V q), 1 ≤ F → A.IsHermitian → HasBlock (F * T) T α A →
    ∀ t δ : ℝ, 0 < δ → δ ≤ 1 → ApproxOn
      (F * ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊)
      ⌈C * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ δ
      (NormedSpace.exp ((Complex.I * t) • A)) := by
  let s : ℕ × ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2
  have key : PolyBound s fun p => p.2.2.1 * amplifyDepth 2 (sumDepth q (indexSize p.2.2.2)
      (p.1 + (p.2.1 + indexSize p.2.2.2)) (p.2.2.2 * prodDepth p.2.1 (indexSize p.2.2.2) (p.2.2.2 * p.2.1)))
        (2 * (p.2.1 + indexSize p.2.2.2 + indexSize p.2.2.2 + 1) ^ 2 + 1) +
        (p.2.1 + indexSize p.2.2.2 + indexSize p.2.2.2 + 2) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2.1 := .of_le fun p => by simp only [s]; omega
    have h4 : PolyBound s fun p => p.2.2.2 := .of_le fun p => by simp only [s]; omega
    have hw := (h2.add h4.indexSize).add h4.indexSize
    exact (h3.mul ((h4.sumDepth q (h1.add (h2.add h4.indexSize)) (h4.mul (h2.prodDepth h4
      (h4.mul h2)))).amplifyDepth 2 hw)).add (hw.add (.const 2))
  obtain ⟨C, K, key⟩ := key
  refine ⟨C * 140 ^ K, K, fun V _ _ F T α A hF hA h t δ hδ hδ1 => ?_⟩
  have ha : 0 ≤ α * |t| := mul_nonneg h.pos.le (abs_nonneg t)
  set r := ⌈4 * (α * |t|)⌉₊ + 1 with hr
  set n := ⌈Real.log (22 * (r : ℝ) / δ)⌉₊ with hn
  have hr0 : 0 < r := Nat.succ_pos _
  have h1 := h.evolution hq hA t (r := r) (n := n) (k := indexSize n) (m := indexSize n) hr0
    (by rw [hr]; push_cast; linarith [Nat.le_ceil (4 * (α * |t|))])
    (taylor_bound (by exact_mod_cast hr0) hδ) hδ1 ((Nat.le_add_right n 2).trans (indexSize_spec n))
    (indexSize_spec n)
  have hk := key (Fintype.card V, T, r, n)
  have hM : (1 : ℝ) ≤ T + Fintype.card V + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hp := parameter_bound ha hδ hδ1 hM
  rw [← hr, ← hn] at hp
  have hb : ((C * (s (Fintype.card V, T, r, n) + 1) ^ K : ℕ) : ℝ) ≤ ((C * 140 ^ K : ℕ) : ℝ) *
      ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K := by
    push_cast
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) hp) K)
      (Nat.cast_nonneg C)
    simp only [s]
    push_cast
    ring
  have hN := hb.trans (Nat.le_ceil _)
  have hN' : C * (s (Fintype.card V, T, r, n) + 1) ^ K ≤ ⌈((C * 140 ^ K : ℕ) : ℝ) *
      ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ K⌉₊ := by exact_mod_cast hN
  dsimp only at hk
  refine h1.mono (le_trans ?_ (Nat.mul_le_mul_left F (((Nat.le_add_right _ _).trans hk).trans hN')))
    (((Nat.le_add_left _ _).trans hk).trans hN') le_rfl
  -- the factor in the depth
  have e1 : n * (F * T) = F * (n * T) := by ring
  have h2 : n * prodDepth T (indexSize n) (n * (F * T)) ≤ F * (n * prodDepth T (indexSize n) (n * T)) := by
    rw [e1]
    exact (Nat.mul_le_mul_left n (prodDepth_mul_le hF _ _ _)).trans_eq (mul_left_comm _ _ _)
  calc _ ≤ r * amplifyDepth 2 (F * sumDepth q (indexSize n) (Fintype.card V + (T + indexSize n))
        (n * prodDepth T (indexSize n) (n * T))) (2 * (T + indexSize n + indexSize n + 1) ^ 2 + 1) :=
        Nat.mul_le_mul_left r (amplifyDepth_mono ((sumDepth_mono le_rfl h2).trans
          (sumDepth_mul_le hF _ _ _ _)))
    _ ≤ r * (F * amplifyDepth 2 (sumDepth q (indexSize n) (Fintype.card V + (T + indexSize n))
        (n * prodDepth T (indexSize n) (n * T))) (2 * (T + indexSize n + indexSize n + 1) ^ 2 + 1)) :=
        Nat.mul_le_mul_left r (amplifyDepth_mul_le hF _ _ _)
    _ = _ := by ring

/-- **Amplification with slow blocks.** This is `HasBlock.amplify_poly` with a common factor in the depth. -/
theorem amplify_slow {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (hq : 2 ≤ q) {F T : ℕ}
    (hF : 1 ≤ F) {α δ : ℝ} {A U₀ : Op V q} (h : HasBlock (F * T) T α A) (hU₀ : U₀ ∈ unitary (Op V q))
    (hA : ‖A - U₀‖ ≤ δ) (hδ : δ ≤ 1 / 4) :
    ApproxOn (F * ⌈10 * (1 + α) * (T + 1) ^ 2⌉₊) ⌈10 * (1 + α) * (T + 1) ^ 2⌉₊ (11 * δ) U₀ := by
  have hα := h.pos
  refine (h.amplify hq hU₀ hA hδ).mono ((amplifyDepth_mul_le hF _ _ _).trans (Nat.mul_le_mul_left F ?_)) ?_
    le_rfl
  · have h1 := (amplifyDepth_le hα T 0).trans (Nat.le_ceil _)
    rw [zero_add, Nat.cast_zero, add_zero] at h1
    exact_mod_cast h1
  · have h2 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have h3 : ((T + 2 : ℕ) : ℝ) ≤ 10 * (1 + α) * (T + 1) ^ 2 := by
      push_cast
      have h4 : 1 * ((T : ℝ) + 1) ^ 2 ≤ (1 + α) * ((T : ℝ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    exact_mod_cast h3.trans (Nat.le_ceil _)

/-! ### Slow blocks on a region of a larger set of spins -/

section Region
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {S Z : Finset V} {A A₁ A₂ : Op V q}
  {F T T' T₁ T₂ : ℕ} {δ δ' δ₁ δ₂ α α₁ α₂ : ℝ}

/-- The operator `A` has a block at the scale `α` on the spins of `Z`, up to the error `δ`. The number `T`
bounds the work, and the depth is at most `F T`. -/
def SlowOn (Z : Finset V) (F T : ℕ) (δ α : ℝ) (A : Op V q) : Prop :=
  ∃ B : Op Z q, HasBlock (F * T) T α B ∧ ‖embed Z B - A‖ ≤ δ

namespace SlowOn

theorem mono (h : SlowOn Z F T δ α A) (hT : T ≤ T') (hδ : δ ≤ δ') : SlowOn Z F T' δ' α A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono (Nat.mul_le_mul_left F hT) hT, h2.trans hδ⟩

theorem norm_le (h : SlowOn Z F T δ α A) : ‖A‖ ≤ α + δ := by
  obtain ⟨B, h1, h2⟩ := h
  have h3 := norm_sub_le (embed Z B) (embed Z B - A)
  rw [sub_sub_cancel, norm_embed] at h3
  linarith [h1.norm_le]

theorem mono_scale (hq : 2 ≤ q) (hF : 1 ≤ F) (h : SlowOn Z F T δ α A) (hα : α ≤ α₁) :
    SlowOn Z F (T + 1) δ α₁ A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, (h1.mono_scale hq hα).mono (by rw [mul_add, mul_one]; omega) le_rfl, h2⟩

/-- An operator with a block on a smaller region. -/
theorem of_subset (h : S ⊆ Z) (hA : SupportedOn S A) (hB : SlowBlock F T δ α (restrict S A)) :
    SlowOn Z F T δ α A := by
  obtain ⟨B, h1, h2⟩ := hB
  refine ⟨_, h1.extend (Subtype.impEmbedding (· ∈ S) (· ∈ Z) h), ?_⟩
  rw [KernelPhase.embed_extendOp h]
  conv_lhs => rw [← embed_restrict hA]
  rwa [← map_sub, norm_embed]

theorem of_blockOn (hF : 1 ≤ F) (h : KernelPhase.BlockOn Z T δ α A) : SlowOn Z F T δ α A := by
  obtain ⟨B, h1, h2⟩ := h
  exact ⟨B, h1.mono (Nat.le_mul_of_pos_left T hF) le_rfl, h2⟩

theorem mul (h₁ : SlowOn Z F T₁ δ₁ α₁ A₁) (h₂ : SlowOn Z F T₂ δ₂ α₂ A₂) :
    SlowOn Z F (T₁ + T₂) (α₁ * δ₂ + δ₁ * ‖A₂‖) (α₁ * α₂) (A₁ * A₂) := by
  obtain ⟨B₁, h1, h1'⟩ := h₁
  obtain ⟨B₂, h2, h2'⟩ := h₂
  refine ⟨B₁ * B₂, by rw [mul_add]; exact h1.mul h2, ?_⟩
  have e : embed Z (B₁ * B₂) - A₁ * A₂ = embed Z B₁ * (embed Z B₂ - A₂) + (embed Z B₁ - A₁) * A₂ := by
    rw [map_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_))
  · rw [norm_embed]
    exact mul_le_mul h1.norm_le h2' (norm_nonneg _) h1.pos.le
  · exact mul_le_mul_of_nonneg_right h1' (norm_nonneg _)

/-- A small change of the identity. -/
theorem one_add (hq : 2 ≤ q) (hF : 1 ≤ F) (h : SlowOn Z F T δ α (A - 1)) {n : ℕ} (hn : #Z ≤ n) :
    SlowOn Z F (KernelPhase.gateDepth q n T) δ (1 + α) A := by
  obtain ⟨B, h1, h2⟩ := h
  refine ⟨1 + B, ((HasBlock.one (V := Z) (q := q)).add hq h1).mono ?_ ?_, ?_⟩
  · unfold KernelPhase.gateDepth
    rw [Fintype.card_coe, zero_add, Nat.zero_max]
    refine (sumDepth_mul_le hF _ _ _ _).trans (Nat.mul_le_mul_left F ?_)
    exact (sumDepth_mono (Nat.add_le_add_right hn T) le_rfl).trans (Nat.le_add_right _ _)
  · unfold KernelPhase.gateDepth
    rw [Nat.zero_max]; exact Nat.le_add_left _ _
  · rw [map_add, map_one]
    rwa [show 1 + embed Z B - A = embed Z B - (A - 1) by abel]

/-- **Ordered products.** The errors of the factors are relative errors of the product. -/
theorem list_prod {m : List (ℝ × Gate V q)} (h : ∀ p ∈ m, 0 ≤ p.1 ∧ SlowOn Z F T δ (1 + p.1) p.2.op)
    (hδ : 0 ≤ δ) : SlowOn Z F (m.length * T) ((m.map fun p => 1 + p.1).prod * ((1 + δ) ^ m.length - 1))
      (m.map fun p => 1 + p.1).prod (gprod (m.map Prod.snd)) := by
  induction m with
  | nil =>
    refine ⟨1, by simpa using HasBlock.one (V := Z) (q := q), ?_⟩
    rw [map_one, List.map_nil, gprod_nil, sub_self, norm_zero]
    simp
  | cons p m ih =>
    obtain ⟨hp, hpB⟩ := h p List.mem_cons_self
    have ih := ih fun p' hp' => h p' (List.mem_cons_of_mem p hp')
    have h0 : 0 ≤ (m.map fun p => 1 + p.1).prod := by
      obtain ⟨B, h1, -⟩ := ih
      exact h1.pos.le
    have h1 := hpB.mul ih
    have h2 := ih.norm_le
    simp only [List.map_cons, gprod_cons, List.prod_cons, List.length_cons]
    refine h1.mono (by ring_nf; exact le_rfl) ?_
    set π := (m.map fun p => 1 + p.1).prod with hπ
    have h3 : 1 ≤ (1 + δ) ^ m.length := one_le_pow₀ (by linarith)
    calc (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + δ * ‖gprod (m.map Prod.snd)‖
        ≤ (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + δ * (π + π * ((1 + δ) ^ m.length - 1)) := by gcongr
      _ = (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + 1 * (δ * (π * (1 + δ) ^ m.length)) := by ring
      _ ≤ (1 + p.1) * (π * ((1 + δ) ^ m.length - 1)) + (1 + p.1) * (δ * (π * (1 + δ) ^ m.length)) := by
          gcongr; linarith
      _ = (1 + p.1) * π * ((1 + δ) ^ (m.length + 1) - 1) := by ring

/-- Products of weak gates with bounded total size have blocks at the scale `3`. -/
theorem gprod_weak (hq : 2 ≤ q) (hF : 1 ≤ F) {m : List (ℝ × Gate V q)}
    (h : ∀ p ∈ m, 0 ≤ p.1 ∧ SlowOn Z F T δ (1 + p.1) p.2.op) (hδ : 0 ≤ δ) {n : ℕ} (hn : m.length ≤ n)
    (hs : (m.map Prod.fst).sum ≤ 1) (hnδ : n * δ ≤ 1) :
    SlowOn Z F (n * T + 1) (6 * (n * δ)) 3 (gprod (m.map Prod.snd)) := by
  have h1 := list_prod h hδ
  have hn' : (m.length : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (m.map fun p => 1 + p.1).prod ≤ 3 := by
    have h3 : ∀ m : List (ℝ × Gate V q), (∀ p ∈ m, 0 ≤ p.1) →
        0 ≤ (m.map fun p => 1 + p.1).prod ∧
          (m.map fun p => 1 + p.1).prod ≤ Real.exp (m.map Prod.fst).sum := fun m hm => by
      induction m with
      | nil => simp
      | cons p m ih =>
        obtain ⟨i1, i2⟩ := ih fun p' hp' => hm p' (List.mem_cons_of_mem p hp')
        have hp := hm p List.mem_cons_self
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ⟨mul_nonneg (by linarith) i1, ?_⟩
        rw [Real.exp_add]
        exact mul_le_mul (by linarith [Real.add_one_le_exp p.1]) i2 i1 (Real.exp_pos _).le
    have h4 := (h3 m fun p hp => (h p hp).1).2.trans (Real.exp_le_exp.mpr hs)
    linarith [Real.exp_one_lt_d9]
  have h0 : 0 ≤ (m.map fun p => 1 + p.1).prod := by
    obtain ⟨B, h1, -⟩ := h1
    exact h1.pos.le
  refine (h1.mono_scale hq hF h2).mono (Nat.add_le_add_right (Nat.mul_le_mul_right T hn) 1) ?_
  have h5 : (1 + δ) ^ m.length ≤ Real.exp (n * δ) := by
    calc (1 + δ) ^ m.length ≤ Real.exp δ ^ m.length :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) _
      _ = Real.exp (m.length * δ) := (Real.exp_nat_mul δ m.length).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn' hδ)
  have h6 := GateCalculus.exp_sub_one_le_two_mul (x := n * δ) (by positivity) hnδ
  calc _ ≤ 3 * (2 * (n * δ)) := mul_le_mul h2 (by linarith) (by
        linarith [one_le_pow₀ (n := m.length) (show 1 ≤ 1 + δ by linarith)]) (by norm_num)
    _ = _ := by ring

end SlowOn

/-- **Rows with slow blocks.** A row `F Q_i F⁻¹` with a product of at most `T` weak gates on `Z`, of total
size at most one, has a block at the scale `9` on `Z`. -/
theorem slowOn_gateRow (hq : 2 ≤ q) (hF : 1 ≤ F) (w : Word V q) {i : V} (hi : i ∈ Z)
    {m : List (ℝ × Gate V q)} (h : ∀ p ∈ m, SlowGate F T δ p.1 p.2 ∧ p.2.supp ⊆ Z) (hδ : 0 ≤ δ)
    (hT : m.length ≤ T) (hs : (m.map Prod.fst).sum ≤ 1) (hTδ : 6 * (T * δ) ≤ 1) {n : ℕ} (hn : #Z ≤ n) :
    SlowOn Z F (KernelPhase.rowDepth q n T) (42 * (T * δ)) 9 (gateRow (m.map Prod.snd) w i) := by
  have hTδ0 : 0 ≤ T * δ := by positivity
  have key : ∀ {g : Gate V q} {A : Op V q} {a : ℝ}, g.supp ⊆ Z → SupportedOn g.supp A →
      SlowBlock F T δ a (restrict g.supp (A - 1)) →
        SlowOn Z F (KernelPhase.gateDepth q n T) δ (1 + a) A :=
    fun hg hA hB => (SlowOn.of_subset hg (hA.sub (SupportedOn.one _)) hB).one_add hq hF hn
  have hpos : ∀ {g : Gate V q} {a : ℝ}, SlowGate F T δ a g → 0 ≤ a := fun h => by
    obtain ⟨B, h1, -⟩ := h.op
    exact h1.pos.le
  -- the product and its inverse
  have h1 := SlowOn.gprod_weak hq hF (m := m) (fun p hp => ⟨hpos (h p hp).1,
    key (h p hp).2 p.2.supp_op (h p hp).1.op⟩) hδ hT hs (by linarith)
  have h2 := SlowOn.gprod_weak hq hF (m := m.reverse.map fun p => (p.1, p.2.symm)) (Z := Z)
    (T := KernelPhase.gateDepth q n T) (δ := δ) (fun p hp => by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨h3, h4⟩ := h p' (List.mem_reverse.mp hp')
      exact ⟨hpos h3, key h4 p'.2.supp_inv h3.inv⟩) hδ (n := T) (by simpa using hT) (by
      rw [List.map_map]
      have e : (Prod.fst ∘ fun p : ℝ × Gate V q => (p.1, p.2.symm)) = Prod.fst := rfl
      rwa [e, List.map_reverse, List.sum_reverse]) (by linarith)
  have e2 : gprod ((m.reverse.map fun p => (p.1, p.2.symm)).map Prod.snd) = ginv (m.map Prod.snd) := by
    rw [ginv_eq_gprod, List.map_map, ← List.map_reverse, List.map_map]; rfl
  rw [e2] at h2
  have h3 := (h1.mul (.of_blockOn hF (KernelPhase.blockOn_wrongLetter hq w hi))).mul h2
  rw [← gateRow] at h3
  have e3 : (3 : ℝ) * 1 * 3 = 9 := by norm_num
  rw [e3] at h3
  refine h3.mono (le_of_eq (by unfold KernelPhase.rowDepth; ring)) ?_
  have h4 := h2.norm_le
  have h5 := norm_wrongLetter_le w i
  have h6 : 6 * (T * δ) * ‖wrongLetter w i‖ ≤ 6 * (T * δ) * 1 := mul_le_mul_of_nonneg_left h5 (by linarith)
  have h7 : (3 * 0 + 6 * (T * δ) * ‖wrongLetter w i‖) * ‖ginv (m.map Prod.snd)‖ ≤ (6 * (T * δ) * 1) * 4 :=
    mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by linarith)
  linarith

end Region

open KernelPhase

/-! ### The Hamiltonian of rows with slow blocks -/

section Ham
variable {V ι : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z : Finset V} {J : Finset ι}
  {Q : ι → Op V q} {F n T : ℕ} {δ : ℝ}

/-- The Hamiltonian `∑ q_i† q_i` of rows with slow blocks is close to a Hermitian operator with an exact
block, as in `KernelPhase.exists_ham`. -/
theorem exists_ham {Cs Ks : ℕ} (hF : 1 ≤ F) (hsum : ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type)
      [Fintype ι] (F : ℕ) (T : ι → ℕ) (β : ι → ℝ) (B : ι → Op V q) (c : ι → ℂ) (α : ℝ), 1 ≤ F →
      (∀ i, HasBlock (F * T i) (T i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
      HasBlock (F * (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks))
        (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks) α (∑ i, c i • B i))
    (hZ : #Z ≤ n) (hJ : #J ≤ n) (hQ : ∀ i ∈ J, SlowOn Z F T δ 9 (Q i)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ B : Op Z q, B.IsHermitian ∧ HasBlock (F * (Cs * (n + n + n * (2 * T) + 1) ^ Ks))
        (Cs * (n + n + n * (2 * T) + 1) ^ Ks) (81 * n + 1) B ∧
      ‖embed Z B - rowHam Q J‖ ≤ 19 * n * δ ∧ ‖rowHam Q J‖ ≤ 100 * n := by
  choose B hB hB' using fun i : J => hQ i i.2
  have hn : (#J : ℝ) ≤ n := by exact_mod_cast hJ
  have hQn : ∀ i : J, ‖Q i‖ ≤ 10 := fun i => (hQ i i.2).norm_le.trans (by linarith)
  have e : rowHam Q J = ∑ i : J, (Q i)ᴴ * Q i := rfl
  refine ⟨∑ i, (B i)ᴴ * B i,
    isSelfAdjoint_sum _ fun i _ => isHermitian_conjTranspose_mul_self (B i), ?_, ?_, ?_⟩
  · have h1 := hsum Z J F (fun _ => 2 * T) (fun _ => 81) (fun i => (B i)ᴴ * B i) (fun _ => 1) (81 * n + 1) hF
      (fun i => by
        have h2 := (hB i).conjTranspose.mul (hB i)
        rw [← two_mul, ← two_mul, mul_left_comm] at h2
        norm_num at h2
        exact h2) (by positivity) (by
        simp only [norm_one, one_mul, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        linarith)
    simp only [one_smul, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h1
    have h2 : Cs * (#Z + #J + #J * (2 * T) + 1) ^ Ks ≤ Cs * (n + n + n * (2 * T) + 1) ^ Ks := by gcongr
    exact h1.mono (Nat.mul_le_mul_left F h2) h2
  · rw [e, map_sum, ← sum_sub_distrib]
    have h1 : ∀ i : J, ‖embed Z ((B i)ᴴ * B i) - (Q i)ᴴ * Q i‖ ≤ 19 * δ := fun i => by
      have e1 : embed Z ((B i)ᴴ * B i) - (Q i)ᴴ * Q i =
          (embed Z (B i))ᴴ * (embed Z (B i) - Q i) + (embed Z (B i) - Q i)ᴴ * Q i := by
        rw [map_mul, embed_conjTranspose, conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖(embed Z (B i))ᴴ * (embed Z (B i) - Q i)‖ ≤ 9 * δ := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hB' i) (norm_nonneg _) (by norm_num))
        rw [Matrix.l2_opNorm_conjTranspose, norm_embed]; exact (hB i).norm_le
      have h3 : ‖(embed Z (B i) - Q i)ᴴ * Q i‖ ≤ δ * 10 := by
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ (hQn i) (norm_nonneg _) hδ)
        rw [Matrix.l2_opNorm_conjTranspose]; exact hB' i
      linarith
    refine (norm_sum_le_of_le _ fun i _ => h1 i).trans ?_
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    nlinarith
  · rw [e]
    refine (norm_sum_le_of_le (n := fun _ => 100) _ fun i _ => ?_).trans ?_
    · refine (norm_mul_le _ _).trans ?_
      rw [Matrix.l2_opNorm_conjTranspose]
      nlinarith [hQn i, norm_nonneg (Q i)]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

end Ham

/-! ### The circuit -/

section Phase
variable {V ι : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {Z : Finset V} {J : Finset ι}
  {Q : ι → Op V q} {F n T E : ℕ} {δ : ℝ}

/-- The phase about the kernel projection for rows with slow blocks, as in `KernelPhase.exists_circuit`. -/
theorem exists_circuit (hq : 2 ≤ q) (hF : 1 ≤ F) {Cs Ks Ce Ke : ℕ}
    (hsum : ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type)
      [Fintype ι] (F : ℕ) (T : ι → ℕ) (β : ι → ℝ) (B : ι → Op V q) (c : ι → ℂ) (α : ℝ), 1 ≤ F →
      (∀ i, HasBlock (F * T i) (T i) (β i) (B i)) → 0 < α → ∑ i, ‖c i‖ * β i ≤ α →
      HasBlock (F * (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks))
        (Cs * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ Ks) α (∑ i, c i • B i))
    (hevo : ∀ (V : Type) [Fintype V] [DecidableEq V] (F T : ℕ) (α : ℝ) (A : Op V q), 1 ≤ F →
      A.IsHermitian → HasBlock (F * T) T α A → ∀ t δ : ℝ, 0 < δ → δ ≤ 1 → ApproxOn
        (F * ⌈Ce * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ Ke⌉₊)
        ⌈Ce * ((1 + α * |t|) * (T + Fintype.card V + 1) * (1 + Real.log (1 / δ))) ^ Ke⌉₊ δ
        (NormedSpace.exp ((Complex.I * t) • A)))
    (hZ : #Z ≤ n) (hJ : #J ≤ n) (hQ : ∀ i ∈ J, SupportedOn Z (Q i) ∧ SlowOn Z F T δ 9 (Q i))
    (hgap : ∀ k, (rowHam_isHermitian Q J).eigenvalues k = 0 ∨
      1 / 2 ≤ (rowHam_isHermitian Q J).eigenvalues k)
    (hδ : 0 ≤ δ) (hδE : δ * (1672 * (timeBound E * n) + 1 : ℕ) ≤ Real.exp (-E)) {z : ℂ} (hz : ‖z‖ = 1) {N : ℕ}
    (hN : 60 * (phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)) + 1) ^ 2 ≤ N) :
    ∃ U₀ : Op Z q, embed Z U₀ = phase (rowProj Q J) z ∧ ApproxOn (F * N) N (Real.exp (-E)) U₀ := by
  have hE1 : Real.exp (-(E : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hηE := exp_ten_le E
  have hη0 : 0 < Real.exp (-((E : ℝ) + 10)) := Real.exp_pos _
  have eη : 1 + Real.log (1 / Real.exp (-((E : ℝ) + 10))) = E + 11 := by
    rw [one_div, ← Real.exp_neg, Real.log_exp]; ring
  set η := Real.exp (-((E : ℝ) + 10)) with hη
  have eδ : δ * (1672 * (timeBound E * n) + 1 : ℕ) = 1672 * (timeBound E * (n * δ)) + δ := by push_cast; ring
  rw [eδ] at hδE
  have hgn : 0 ≤ (timeBound E : ℝ) * (n * δ) := by positivity
  -- the Hamiltonian and the Gaussian average
  obtain ⟨B, hBh, hB, hBH, hHn⟩ := exists_ham hF (fun V _ _ ι _ => hsum V ι) hZ hJ
    (fun i hi => (hQ i hi).2) hδ (by linarith)
  have eH : Cs * (n + n + n * (2 * T) + 1) ^ Ks = hamCost Cs Ks n T := by unfold hamCost; rfl
  rw [eH] at hB
  obtain ⟨m, t, c, hm, ht, hc, hcs, hP⟩ := exists_gauss_sum hHn hgap E
  -- circuits for the exponentials
  have hU : ∀ i, ∃ A : Op Z q, HasBlock (F * expCost Ce Ke n E (hamCost Cs Ks n T))
      (expCost Ce Ke n E (hamCost Cs Ks n T)) 1 A ∧
        ‖A - NormedSpace.exp ((Complex.I * t i) • B)‖ ≤ η := fun i => by
    have h1 := hevo Z F (hamCost Cs Ks n T) (81 * n + 1) B hF hBh hB (t i) η hη0 (by linarith)
    rw [eη, Fintype.card_coe] at h1
    have h2 : ⌈(Ce : ℝ) * ((1 + (81 * n + 1) * |t i|) * (hamCost Cs Ks n T + #Z + 1) * (E + 11)) ^ Ke⌉₊ ≤
        expCost Ce Ke n E (hamCost Cs Ks n T) := by
      refine Nat.ceil_le.mpr ?_
      have h3 : (#Z : ℝ) ≤ n := by exact_mod_cast hZ
      have h4 := ht i
      have h5 : 0 ≤ |t i| := abs_nonneg _
      unfold expCost
      push_cast
      gcongr
    exact (h1.mono (Nat.mul_le_mul_left F h2) h2 le_rfl).exists_block
  choose A hA hA' using hU
  -- the sum
  have hA5 : HasBlock (F * phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)))
      (phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T))) 5
      (∑ o, phaseCoeff z c o • phaseTerms A o) := by
    have h1 := hsum Z (Option (Fin m)) F (fun _ => expCost Ce Ke n E (hamCost Cs Ks n T)) (fun _ => 1)
      (phaseTerms A) (phaseCoeff z c) 5 hF (fun o => by
        cases o with
        | none => exact HasBlock.one.mono (Nat.zero_le _) (Nat.zero_le _)
        | some i => exact hA i) (by norm_num) (by
        rw [Fintype.sum_option]
        simp only [phaseCoeff, Option.elim_none, Option.elim_some, norm_one, mul_one, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc _)]
        rw [← mul_sum]
        have h0 : 0 ≤ ∑ i, c i := sum_nonneg fun i _ => hc i
        nlinarith [norm_nonneg (z - 1), norm_sub_one_le_two hz])
    rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, Fintype.card_coe, smul_eq_mul] at h1
    have h2 : m + 1 ≤ termCount n E := by unfold termCount; exact Nat.add_le_add_right hm 1
    have h3 : Cs * (#Z + (m + 1) + (m + 1) * expCost Ce Ke n E (hamCost Cs Ks n T) + 1) ^ Ks ≤
        phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)) := by
      unfold phaseCost
      gcongr
    exact h1.mono (Nat.mul_le_mul_left F h3) h3
  -- the distance to the phase, and the amplification
  have hφ : embed Z (restrict Z (phase (rowProj Q J) z)) = phase (rowProj Q J) z :=
    embed_restrict (supportedOn_phase (supportedOn_rowProj fun i hi => (hQ i hi).1) z)
  have hclose := norm_phase_sum_le hBh hBH hδ hη0.le ht hc hcs hA' hP hz
  rw [← hφ, ← map_sub, norm_embed] at hclose
  have hUu : restrict Z (phase (rowProj Q J) z) ∈ unitary (Op Z q) := by
    rw [← embed_mem_unitary_iff (V := V), hφ]; exact phase_mem_unitary (rowProj_isProj Q J) hz
  refine ⟨restrict Z (phase (rowProj Q J) z), hφ, ?_⟩
  have h1 := amplify_slow hq hF hA5 hUu hclose (by linarith)
  generalize phaseCost Cs Ks n E (expCost Ce Ke n E (hamCost Cs Ks n T)) = X at h1 hN
  have h2 : ⌈10 * (1 + (5 : ℝ)) * ((X : ℝ) + 1) ^ 2⌉₊ ≤ N := by
    refine Nat.ceil_le.mpr ?_
    have h3 : ((60 * (X + 1) ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h3
    linarith
  exact h1.mono (Nat.mul_le_mul_left F h2) h2 (by linarith)

end Phase

/-- **Phases about kernel projections of rows with slow blocks.** This is `KernelPhase.exists_kernel_phase`
with a common factor `F` in the depth. The number of work spins does not depend on `F`. -/
theorem exists_kernel_phase (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V ι : Type} [Fintype V]
    [DecidableEq V] {Z : Finset V} {J : Finset ι} {Q : ι → Op V q} {F n T E : ℕ} {δ : ℝ}, 1 ≤ F → #Z ≤ n →
    #J ≤ n → (∀ i ∈ J, SupportedOn Z (Q i) ∧ SlowOn Z F T δ 9 (Q i)) → (∀ k,
      (rowHam_isHermitian Q J).eigenvalues k = 0 ∨ 1 / 2 ≤ (rowHam_isHermitian Q J).eigenvalues k) →
    0 ≤ δ → δ * (C * (n + T + E + 1) ^ K : ℕ) ≤ Real.exp (-E) → ∀ z : ℂ, ‖z‖ = 1 →
    ∃ U₀ : Op Z q, embed Z U₀ = phase (rowProj Q J) z ∧ ApproxOn (F * (C * (n + T + E + 1) ^ K))
      (C * (n + T + E + 1) ^ K) (Real.exp (-E)) U₀ := by
  obtain ⟨Cs, Ks, hsum⟩ := sum_slow q hq
  obtain ⟨Ce, Ke, hevo⟩ := evolution_slow q hq
  -- the costs as functions of `(n, T, E)`
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  have key : PolyBound s fun p => 60 * (phaseCost Cs Ks p.1 p.2.2 (expCost Ce Ke p.1 p.2.2
      (hamCost Cs Ks p.1 p.2.1)) + 1) ^ 2 + (1672 * (timeBound p.2.2 * p.1) + 1) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    have hg : PolyBound s fun p => timeBound p.2.2 := by
      unfold timeBound
      exact (PolyBound.const 6).mul (h3.add (.const 10))
    have hN : PolyBound s fun p => ruleDegree p.1 p.2.2 := by
      unfold ruleDegree
      exact (PolyBound.const 2).mul ((((hg.add (.const 2)).mul ((PolyBound.const 100).mul h1)).add
        ((PolyBound.const 16).mul hg)).add h3 |>.add (.const 10))
    have hH : PolyBound s fun p => hamCost Cs Ks p.1 p.2.1 := by
      unfold hamCost
      exact (PolyBound.const Cs).mul ((((h1.add h1).add (h1.mul ((PolyBound.const 2).mul h2))).add
        (.const 1)).pow Ks)
    have hU : PolyBound s fun p => expCost Ce Ke p.1 p.2.2 (hamCost Cs Ks p.1 p.2.1) := by
      unfold expCost
      exact (PolyBound.const Ce).mul ((((PolyBound.const 1).add ((((PolyBound.const 81).mul h1).add
        (.const 1)).mul hg)).mul ((hH.add h1).add (.const 1))).mul (h3.add (.const 11)) |>.pow Ke)
    have hm : PolyBound s fun p => termCount p.1 p.2.2 := by
      unfold termCount
      exact (((PolyBound.const 2).mul hg).mul (hN.add (.const 1))).add (.const 1)
    have hA : PolyBound s fun p => phaseCost Cs Ks p.1 p.2.2
        (expCost Ce Ke p.1 p.2.2 (hamCost Cs Ks p.1 p.2.1)) := by
      unfold phaseCost
      exact (PolyBound.const Cs).mul ((((h1.add hm).add (hm.mul hU)).add (.const 1)).pow Ks)
    exact ((PolyBound.const 60).mul ((hA.add (.const 1)).pow 2)).add
      (((PolyBound.const 1672).mul (hg.mul h1)).add (.const 1))
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, ?_⟩
  intro V ι _ _ Z J Q F n T E δ hF hZ hJ hQ hgap hδ hδE z hz
  have hcost := key (n, T, E)
  simp only [s] at hcost
  refine exists_circuit hq hF (fun V _ _ ι _ => hsum V ι) (fun V _ _ => hevo V) hZ hJ hQ hgap hδ
    (le_trans (mul_le_mul_of_nonneg_left ?_ hδ) hδE) hz ((Nat.le_add_right _ _).trans hcost)
  exact_mod_cast (Nat.le_add_left _ _).trans hcost

/-- **Rows with slow blocks.** This is `RowBlocks` for gates with a common factor `F` in the depth of their
blocks. -/
def SlowRow {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] (w : Word V q) (F T : ℕ) (δ : ℝ)
    (Z : Finset V) (i : V) (A : Op V q) : Prop :=
  i ∈ Z ∧ ∃ m : List (ℝ × Gate V q), A = gateRow (m.map Prod.snd) w i ∧ m.length ≤ T ∧
    (m.map Prod.fst).sum ≤ 1 ∧ ∀ p ∈ m, SlowGate F T δ p.1 p.2 ∧ p.2.supp ⊆ Z

/-! ### Borrowed sites -/

section Lattice
variable {L q : ℕ} [NeZero L] [NeZero q]

/-- **A circuit with borrowed sites.** A circuit of depth `D` on the spins of `Z` with `N` work spins becomes
a nearest-neighbor circuit that uses blank sites of `A` as work spins. -/
theorem exists_borrowed_circuit {x : Site L} {Xd Xw X₂ D N : ℕ} {ε : ℝ} {U₀ : Op (nbhd {x} Xd) q}
    (h : ApproxOn D N ε U₀) (hd : Xd ≤ Xw) (hX : 2 * Xw ≤ X₂) {A : Finset (Site L)} (hN : N ≤ #A)
    (hA : A ⊆ nbhd {x} Xw) (hdA : Disjoint (nbhd {x} Xd) A) :
    ∃ U : Op (Site L) q, DepthOn (nbhd {x} X₂) (D * (16 * Xw + 10)) U ∧ ∀ ψ : Word (Site L) q → ℂ, Blank A ψ →
      vnorm (U *ᵥ ψ - embed (nbhd {x} Xd) U₀ *ᵥ ψ) ≤ ε * vnorm ψ := by
  obtain ⟨a, b, n, hnL, hn0, hn, h1, h2⟩ := exists_square x Xw
  let f : Fin N → Site L := fun k => (A.equivFin.symm (Fin.castLE hN k)).1
  have hf : Function.Injective f := fun k k' hk =>
    Fin.castLE_injective hN (A.equivFin.symm.injective (Subtype.ext hk))
  have hfA : ∀ k, f k ∈ A := fun k => (A.equivFin.symm (Fin.castLE hN k)).2
  let e : nbhd {x} Xd ⊕ Fin N ↪ Site L := ⟨Sum.elim Subtype.val f,
    Function.Injective.sumElim Subtype.val_injective hf fun y k h =>
      Finset.disjoint_left.mp hdA y.2 (h ▸ hfA k)⟩
  have he : ∀ y, e y ∈ box a b n n := fun y => by
    rcases y with y | k
    · exact h1 (nbhd_mono Subset.rfl hd y.2)
    · exact h1 (hA (hfA k))
  obtain ⟨U, hU, hUe⟩ := h.on_box hnL hnL hn0 hn0 e he
  have e1 : extendOp (Function.Embedding.inl.trans e) U₀ = embed (nbhd {x} Xd) U₀ := by
    rw [← KernelPhase.extendOp_subtype]; rfl
  rw [e1] at hUe
  refine ⟨U, (hU.mono_region (h2.trans (nbhd_mono Subset.rfl hX))).mono_depth
    (Nat.mul_le_mul_left D (by omega)), fun ψ hψ => ?_⟩
  -- the test of the work spins does nothing on blank vectors
  have e2 : letterProj (univ.map (Function.Embedding.inr.trans e)) 0 *ᵥ ψ = ψ := by
    funext v
    rw [letterProj, mulVec_diagonal]
    by_cases hv : ψ v = 0
    · rw [hv, mul_zero]
    · rw [if_pos, one_mul]
      intro y hy
      obtain ⟨k, -, rfl⟩ := mem_map.mp hy
      exact hψ v hv _ (hfA k)
  have e3 : U *ᵥ ψ - embed (nbhd {x} Xd) U₀ *ᵥ ψ =
      (U * letterProj (univ.map (Function.Embedding.inr.trans e)) 0 -
        embed (nbhd {x} Xd) U₀ * letterProj (univ.map (Function.Embedding.inr.trans e)) 0) *ᵥ ψ := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2]
  rw [e3]
  exact (vnorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hUe (vnorm_nonneg ψ))

end Lattice

/-- **Circuits for the phases about kernel projections, with slow blocks.** This is `exists_phaseCircuits`
with a common factor `F` in the depth. The number `N` of borrowed sites does not depend on `F`. -/
theorem exists_phaseCircuits_slow (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {L : ℕ} [NeZero L]
    {w : Word (Site L) q} {l : List (Gate (Site L) q)} {X₁ Xd Xw X₂ F T₀ N T d : ℕ} {δ ε : ℝ}, 1 ≤ F →
    (∀ x : Site L, ∀ i ∈ nbhd {x} X₁, SlowRow w F T₀ δ (nbhd {x} Xd) i (gateRow l w i)) →
    (∀ (J : Finset (Site L)) k, (rowHam_isHermitian (gateRow l w) J).eigenvalues k = 0 ∨
      1 / 2 ≤ (rowHam_isHermitian (gateRow l w) J).eigenvalues k) →
    Xd ≤ Xw → 2 * Xw ≤ X₂ → 0 < ε → ε ≤ 1 → C * (Xd + T₀ + Real.log (1 / ε) + 1) ^ K ≤ N → δ * N ≤ ε →
    N ≤ T → F * N * (16 * Xw + 10) ≤ d → PhaseCircuits w X₁ Xd Xw X₂ T d ε l := by
  obtain ⟨C, K, hphase⟩ := exists_kernel_phase q hq
  -- the costs as functions of `(Xd, T₀, E)`
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  let cost : ℕ × ℕ × ℕ → ℕ := fun p =>
    C * ((2 * p.1 + 1) ^ 2 + rowDepth q ((2 * p.1 + 1) ^ 2) p.2.1 + p.2.2 + 1) ^ K
  have key : PolyBound s fun p => cost p + 126 * p.2.1 * (cost p + 1) := by
    have h1 : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have h2 : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have h3 : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    have hn : PolyBound s fun p => (2 * p.1 + 1) ^ 2 := (((PolyBound.const 2).mul h1).add (.const 1)).pow 2
    have hs : PolyBound s fun p => sumDepth q 2 ((2 * p.1 + 1) ^ 2 + p.2.1) p.2.1 := by
      unfold sumDepth
      exact ((PolyBound.const 2).mul (.const _)).add (h2.mul (((hn.add h2).add (.const 1)).mul (.const _)))
    have hr : PolyBound s fun p => rowDepth q ((2 * p.1 + 1) ^ 2) p.2.1 := by
      unfold rowDepth gateDepth
      exact ((PolyBound.const 2).mul ((h2.mul (hs.add (h2.add (.const 2)))).add (.const 1))).add (.const _)
    have hc : PolyBound s cost := (PolyBound.const C).mul ((((hn.add hr).add h3).add (.const 1)).pow K)
    exact hc.add (((PolyBound.const 126).mul h2).mul (hc.add (.const 1)))
  obtain ⟨C', K', key⟩ := key
  refine ⟨C' * 2 ^ K', K', ?_⟩
  intro L _ w l X₁ Xd Xw X₂ F T₀ N T d δ ε hF hrow hgap hdw hwX hε hε1 hN hδN hNT hd x z hz A hAT hAw hdA
  -- the natural number `E` with `ε / 3 ≤ e^{-E} ≤ ε`
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set E := ⌈Real.log (1 / ε)⌉₊ with hE
  have hE1 : Real.log (1 / ε) ≤ E := Nat.le_ceil _
  have hE2 : (E : ℝ) ≤ Real.log (1 / ε) + 1 := (Nat.ceil_lt_add_one hlog).le
  have hεE : Real.exp (-(E : ℝ)) ≤ ε := by
    calc Real.exp (-(E : ℝ)) ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (neg_le_neg hE1)
      _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  have hεE' : ε ≤ 3 * Real.exp (-(E : ℝ)) := by
    have h1 : Real.exp (-(Real.log (1 / ε) + 1)) ≤ Real.exp (-(E : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hE2)
    have h2 : ε = Real.exp 1 * Real.exp (-(Real.log (1 / ε) + 1)) := by
      rw [← Real.exp_add, one_div, Real.log_inv, show 1 + -(-Real.log ε + 1) = Real.log ε by ring,
        Real.exp_log hε]
    rw [h2]
    exact mul_le_mul (by linarith [Real.exp_one_lt_d9]) h1 (Real.exp_pos _).le (by norm_num)
  -- the number `N` bounds the costs
  have hcost : cost (Xd, T₀, E) + 126 * T₀ * (cost (Xd, T₀, E) + 1) ≤ N := by
    refine (key (Xd, T₀, E)).trans ?_
    have h1 : ((C' * (s (Xd, T₀, E) + 1) ^ K' : ℕ) : ℝ) ≤ N := by
      refine le_trans ?_ hN
      simp only [s]
      push_cast
      rw [mul_assoc, ← mul_pow]
      have : (0 : ℝ) ≤ Xd := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) K') (Nat.cast_nonneg _)
    exact_mod_cast h1
  -- the error of the blocks may be taken nonnegative
  set δ' := max δ 0 with hδ'
  have hδ0 : 0 ≤ δ' := le_max_right _ _
  have hδN' : δ' * N ≤ ε := by
    rcases le_total δ 0 with h | h
    · rw [hδ', max_eq_right h, zero_mul]; exact hε.le
    · rwa [hδ', max_eq_left h]
  have hδ1 : 126 * (T₀ * δ') * (cost (Xd, T₀, E) + 1) ≤ ε := by
    refine le_trans ?_ hδN'
    have h1 : ((126 * T₀ * (cost (Xd, T₀, E) + 1) : ℕ) : ℝ) ≤ N := by
      exact_mod_cast (Nat.le_add_left _ _).trans hcost
    push_cast at h1
    calc _ = δ' * (126 * T₀ * (cost (Xd, T₀, E) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hδ0
  have hTδ : 0 ≤ T₀ * δ' := by positivity
  have hcost0 : (0 : ℝ) ≤ cost (Xd, T₀, E) := Nat.cast_nonneg _
  have hprod : 0 ≤ T₀ * δ' * cost (Xd, T₀, E) := mul_nonneg hTδ hcost0
  -- the circuit on the ball
  have hball := card_nbhd_singleton_le x Xd
  have hsub : nbhd {x} X₁ ⊆ nbhd {x} Xd := fun i hi => (hrow x i hi).1
  have hgate : ∀ {g : Gate (Site L) q} {a : ℝ}, SlowGate F T₀ δ a g → SlowGate F T₀ δ' a g := fun h => by
    obtain ⟨B, h1, h2⟩ := h.op
    obtain ⟨B', h1', h2'⟩ := h.inv
    exact ⟨h.card_le, ⟨B, h1, h2.trans (le_max_left _ _)⟩, ⟨B', h1', h2'.trans (le_max_left _ _)⟩⟩
  obtain ⟨U₀, hU₀, happ⟩ := hphase (V := Site L) (ι := Site L) (Z := nbhd {x} Xd) (J := nbhd {x} X₁)
    (Q := gateRow l w) (F := F) (n := (2 * Xd + 1) ^ 2) (T := rowDepth q ((2 * Xd + 1) ^ 2) T₀) (E := E)
    (δ := 42 * (T₀ * δ')) hF hball ((card_le_card hsub).trans hball) (fun i hi => by
      obtain ⟨hiZ, m, hm, hmT, hms, hmg⟩ := hrow x i hi
      rw [hm]
      refine ⟨?_, slowOn_gateRow hq hF w hiZ (fun p hp => ⟨hgate (hmg p hp).1,
        (hmg p hp).2⟩) hδ0 hmT hms (by nlinarith) hball⟩
      have h1 : ∀ g ∈ m.map Prod.snd, g.supp ⊆ nbhd {x} Xd := fun g hg => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        exact (hmg p hp).2
      exact ((supportedOn_gprod h1).mul ((supportedOn_wrongLetter w i).mono
        (singleton_subset_iff.mpr hiZ))).mul (supportedOn_ginv h1)) (hgap _) (by positivity) (by
      change 42 * (T₀ * δ') * (cost (Xd, T₀, E) : ℝ) ≤ _
      nlinarith) z hz
  have hN0 : cost (Xd, T₀, E) ≤ N := (Nat.le_add_right _ _).trans hcost
  obtain ⟨U, hU, hUψ⟩ := exists_borrowed_circuit (happ.mono (Nat.mul_le_mul_left F hN0) hN0 hεE) hdw hwX
    (hNT.trans hAT.ge) hAw hdA
  refine ⟨U, hU.mono_depth hd, fun ψ hψ => ?_⟩
  rw [← hU₀]
  exact hUψ ψ hψ

/-! ### The framed list -/

section Framed
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {dist : V → V → ℕ} {K M ℓ D dim : ℕ} {c : ℝ}
  {Ls : List (ℕ × List (Gate V q))}

/-- **The gates that act on a row of the framed list.** For every sublist of the framed list and every site
`i` there is a list `m` of gates with lengths that gives the same row. Every gate of `m` is in a layer of the
framed list, with the length of this layer, and it acts in a ball about `i`. The number of these gates is
polynomial. For large first lengths their scales `e^{-c' r log r}` add up to at most one. -/
theorem exists_acting_framed [NeZero q] (hd : IsDist dist) (h : PreparationList dist K M ℓ c Ls)
    (hball : ∀ x r, #(distBall dist x r) ≤ D * (1 + r) ^ dim) (hℓ : 1 ≤ ℓ) {X₀ : ℕ} (hℓX : ℓ ≤ X₀)
    (hlen : ∀ p ∈ Ls, p.1 ≤ X₀) {c' : ℝ} (hc' : 0 ≤ c')
    (hθ : ∀ N, ∑ r ∈ Ico ℓ N, radiusTail ((K + 2 * (K * M)) * M + K * M) (M * D) dim c' r ≤ 1 / 2)
    {l : List (Gate V q)} (hl : l.Sublist (framedGates ℓ Ls)) (w : Word V q) (i : V) :
    ∃ m : List (ℕ × Gate V q), gateRow l w i = gateRow (m.map Prod.snd) w i ∧
      m.length ≤ actingCount K M D dim X₀ ∧
      (m.map fun e => Real.exp (-(c' * (e.1 * Real.log e.1)))).sum ≤ 1 ∧
      ∀ e ∈ m, (∃ p ∈ framedLayers ℓ Ls, e.1 = p.1 ∧ e.2 ∈ p.2) ∧
        e.2.supp ⊆ distBall dist i ((K + 2 * (K * M)) * M * X₀) := by
  obtain ⟨Fs, hFs, rfl⟩ := exists_sublayers hl
  set K' := K + 2 * (K * M) with hK'
  set C := K' * M + K * M with hC
  -- the layers of the sublist
  have hfst : Fs.map Prod.fst = Ls.map Prod.fst := by
    rw [← map_fst_framedLayers ℓ Ls]; exact map_fst_sublayers hFs
  have hmem : ∀ p' ∈ Fs, ∃ p ∈ framedLayers ℓ Ls, p'.1 = p.1 ∧ p'.2.Sublist p.2 := fun p' hp' => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp'
    have h1 := List.Forall₂.get hFs hn (hFs.length_eq ▸ hn)
    exact ⟨_, List.get_mem _ _, h1⟩
  have hrange : ∀ r ∈ Fs.map Prod.fst, ℓ ≤ r ∧ r < X₀ + 1 := fun r hr => by
    rw [hfst] at hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact ⟨h.le_len p hp, Nat.lt_succ_of_le (hlen p hp)⟩
  have hsort : (Fs.map Prod.fst).Pairwise fun s t => t ≤ s := by
    rw [hfst]; exact List.pairwise_map.mpr h.sorted
  have htotal : (Fs.map Prod.fst).sum ≤ M * X₀ := by
    have h1 := h.sum_len X₀ hℓX
    rwa [← hfst, List.filter_eq_self.mpr fun r hr =>
      decide_eq_true (Nat.lt_succ_iff.mp (hrange r hr).2)] at h1
  have hsum : ∀ p Fs', (p :: Fs') <:+ Fs → (Fs'.map Prod.fst).sum ≤ M * p.1 := fun p Fs' hs => by
    have h1 := (hs.map Prod.fst).sublist
    have h2 := (List.pairwise_cons.mp (hsort.sublist h1)).1
    have h3 := h.sum_len p.1 (hrange p.1 (h1.subset List.mem_cons_self)).1
    refine le_trans ?_ h3
    rw [← hfst, ← List.filter_eq_self.mpr fun r hr => decide_eq_true (h2 r hr)]
    exact List.Sublist.sum_le_sum (((List.sublist_cons_self _ _).trans h1).filter _) fun _ _ => Nat.zero_le _
  obtain ⟨m, h1, h2, h3⟩ := exists_acting (K' := K') (M := M) (β := fun R => D * (1 + R + K * M * ℓ) ^ dim)
    (Fs := Fs) (i := i) hd (fun R R' hR => by dsimp only; gcongr)
    (fun p' hp' => by
      obtain ⟨p, hp, e1, hs⟩ := hmem p' hp'
      exact (framed_layer hd h hball hp).2.1.sublist hs)
    (fun p' hp' g hg => by
      obtain ⟨p, hp, e1, hs⟩ := hmem p' hp'
      rw [e1]
      exact (framed_layer hd h hball hp).2.2.1 g (hs.subset hg)) hsum
    (fun p' hp' R => by
      obtain ⟨p, hp, e1, hs⟩ := hmem p' hp'
      exact ((hs.filter _).length_le).trans ((framed_layer hd h hball hp).2.2.2 i R))
    (supportedOn_wrongLetter w i)
  -- the number of the gates of a layer that act on the row
  have hβ : ∀ r, ℓ ≤ r →
      D * (1 + K' * (M * r) + K * M * ℓ) ^ dim ≤ D * (1 + 2 * (C * r)) ^ dim := fun r hr => by
    refine Nat.mul_le_mul_left D (Nat.pow_le_pow_left ?_ dim)
    have h4 : K * M * ℓ ≤ K * M * r := Nat.mul_le_mul_left _ hr
    have h5 : C * r = K' * (M * r) + K * M * r := by rw [hC]; ring
    omega
  refine ⟨m, h1, ?_, ?_, fun e he => ?_⟩
  · -- the number of all gates
    have h4 := h3 (fun _ => 1) fun _ => zero_le_one
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h4
    have h5 : ((Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ)).sum) ≤
        (actingCount K M D dim X₀ : ℕ) := by
      have h6 : (Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ)).sum ≤
          (Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ)).length •
            ((D * (1 + 2 * (C * X₀)) ^ dim : ℕ) : ℝ) := by
        refine List.sum_le_card_nsmul _ _ fun s hs => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
        obtain ⟨h7, h8⟩ := hrange p.1 (List.mem_map_of_mem hp)
        have h9 := (hβ p.1 h7).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left
          (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left C
            (Nat.lt_succ_iff.mp h8))) 1) dim))
        exact_mod_cast h9
      refine h6.trans ?_
      rw [List.length_map, nsmul_eq_mul]
      have h7 : Fs.length ≤ M * X₀ := by
        refine le_trans ?_ htotal
        have h8 := List.card_nsmul_le_sum (Fs.map Prod.fst) 1 fun r hr => hℓ.trans (hrange r hr).1
        rwa [List.length_map, smul_eq_mul, mul_one] at h8
      exact_mod_cast Nat.mul_le_mul_right _ h7
    exact_mod_cast h4.trans h5
  · -- the total scale
    refine (h3 (fun r => Real.exp (-(c' * (r * Real.log r)))) fun r => (Real.exp_pos _).le).trans ?_
    have e1 : (Fs.map fun p => ((D * (1 + K' * (M * p.1) + K * M * ℓ) ^ dim : ℕ) : ℝ) *
        Real.exp (-(c' * (p.1 * Real.log p.1)))) = (Fs.map Prod.fst).map fun r : ℕ =>
          ((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ) * Real.exp (-(c' * (r * Real.log r))) := by
      rw [List.map_map]; rfl
    rw [e1]
    refine (sum_lengths_le (M := M) hrange (fun r hr => ?_) fun r => by positivity).trans
      ((sum_le_sum fun r hr => ?_).trans ((hθ (X₀ + 1)).trans (by norm_num)))
    · rw [hfst]
      exact count_len_le (hℓ.trans hr) (h.sum_len r hr)
    · have h4 : ((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ) ≤ D * (1 + 2 * C * r) ^ dim := by
        have h5 := hβ r (mem_Ico.mp hr).1
        calc ((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ)
            ≤ ((D * (1 + 2 * (C * r)) ^ dim : ℕ) : ℝ) := by exact_mod_cast h5
          _ = _ := by push_cast; ring
      have h6 := one_le_radius C r
      have h7 : (1 + 2 * (C : ℝ) * r) ^ dim ≤ (1 + 2 * C * r) ^ (2 * dim) := pow_le_pow_right₀ h6 (by omega)
      have h8 := sz_le_half hc' r
      rw [sz] at h8
      have h9 : (M : ℝ) * D ≤ 256 * ((M * D : ℕ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ M * D := by positivity
        nlinarith
      calc (M : ℝ) * (((D * (1 + K' * (M * r) + K * M * ℓ) ^ dim : ℕ) : ℝ) *
            Real.exp (-(c' * (r * Real.log r))))
          ≤ M * ((D * (1 + 2 * C * r) ^ (2 * dim)) * Real.exp (-(c' / 2 * (r * Real.log r)))) := by
            gcongr
            exact h4.trans (mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg D))
        _ = (M * D) * (1 + 2 * C * r) ^ (2 * dim) * Real.exp (-(c' / 2 * (r * Real.log r))) := by ring
        _ ≤ radiusTail C (M * D) dim c' r := by
            rw [radiusTail]
            gcongr
  · -- the gates
    obtain ⟨⟨p', hp', e1, hg⟩, h4⟩ := h2 e he
    obtain ⟨p, hp, e2, hs⟩ := hmem p' hp'
    refine ⟨⟨p, hp, e1.trans e2, hs.subset hg⟩, h4.trans fun y hy => ?_⟩
    rw [mem_distBall] at hy ⊢
    refine hy.trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left K' htotal

end Framed

/-- **Circuits for the phases of the framed lists with slow blocks.** This is `exists_phaseCircuits_framed`
with a common factor `F` in the depth of the blocks. The number `N` of borrowed sites does not depend on
`F`. -/
theorem exists_phaseCircuits_framed_slow (q K M : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C n : ℕ,
    ∀ {c c' : ℝ}, 0 < c → 0 < c' → ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ∀ {L ℓ X₀ X₁ Xd Xw X₂ F T₀ N T d : ℕ} [NeZero L]
      {δ ε : ℝ} {Ls : List (ℕ × List (Gate (Site L) q))}, 1 ≤ F → ℓ₀ ≤ ℓ → ℓ ≤ X₀ →
      PreparationList Site.dist K M ℓ c Ls → (∀ p ∈ Ls, p.1 ≤ X₀) →
      (∀ p ∈ framedLayers ℓ Ls, ∀ g ∈ p.2, SlowGate F T₀ δ (Real.exp (-(c' * (p.1 * Real.log p.1)))) g) →
      X₁ + coneConst K M * X₀ ≤ Xd → Xd ≤ Xw → 2 * Xw ≤ X₂ → 0 < ε → ε ≤ 1 →
      C * (Xd + T₀ + Real.log (1 / ε) + 1) ^ n ≤ N → δ * N ≤ ε → N ≤ T → F * N * (16 * Xw + 10) ≤ d →
      ∀ (w : Word (Site L) q) (l : List (Gate (Site L) q)), l.Sublist (framedGates ℓ Ls) →
        PhaseCircuits w X₁ Xd Xw X₂ T d ε l := by
  obtain ⟨C, n, hphase⟩ := exists_phaseCircuits_slow q hq
  set C₁ := (K + 2 * (K * M)) * M + K * M with hC₁
  refine ⟨C * (1 + 4 * M * (1 + 2 * C₁) ^ 2) ^ n, 3 * n, fun {c c'} hc hc' => ?_⟩
  obtain ⟨ℓ₁, h1, hgap⟩ := exists_gap_framed K M 4 2 hc
  obtain ⟨ℓ₂, h2, hθ⟩ := exists_radiusTail_le C₁ (M * 4) 2 hc'
  refine ⟨max ℓ₁ ℓ₂, h1.trans (le_max_left _ _), ?_⟩
  intro L ℓ X₀ X₁ Xd Xw X₂ F T₀ N T d _ δ ε Ls hF hℓ hℓX h hlen hB hXd hdw hwX hε hε1 hN hδN hNT hd w l hl
  have hℓ1 := (le_max_left _ _).trans hℓ
  have hℓ2 := (le_max_right _ _).trans hℓ
  have hrow := fun i => exists_acting_framed Site.isDist h card_distBall_site_le (h1.trans hℓ1) hℓX hlen
    hc'.le (hθ ℓ hℓ2) hl w i
  have hcone : (K + 2 * (K * M)) * M * X₀ ≤ coneConst K M * X₀ := Nat.mul_le_mul_right X₀ (Nat.le_succ _)
  refine hphase (T₀ := T₀ + actingCount K M 4 2 X₀) hF (fun x i hi => ?_)
    (hgap hℓ1 Site.isDist card_distBall_site_le h hl w) hdw hwX hε hε1 ?_ hδN hNT hd
  · -- the region of a row
    have hsub : distBall Site.dist i ((K + 2 * (K * M)) * M * X₀) ⊆ nbhd {x} Xd := by
      rw [distBall_site_eq_nbhd]
      calc nbhd {i} ((K + 2 * (K * M)) * M * X₀) ⊆ nbhd (nbhd {x} X₁) (coneConst K M * X₀) :=
            nbhd_mono (singleton_subset_iff.mpr hi) hcone
        _ = nbhd {x} (X₁ + coneConst K M * X₀) := nbhd_nbhd _ _ _
        _ ⊆ _ := nbhd_mono Subset.rfl hXd
    obtain ⟨m, h3, h4, h5, h6⟩ := hrow i
    refine ⟨hsub (mem_distBall.mpr (by rw [Site.isDist.self]; exact Nat.zero_le _)),
      m.map fun e => (Real.exp (-(c' * (e.1 * Real.log e.1))), e.2), ?_, ?_, ?_, fun p hp => ?_⟩
    · rw [List.map_map]; exact h3
    · rw [List.length_map]; exact h4.trans (Nat.le_add_left _ _)
    · rw [List.map_map]; exact h5
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨p', hp', e1, hg⟩, h7⟩ := h6 e he
      refine ⟨?_, h7.trans hsub⟩
      have h8 := (hB p' hp' e.2 hg).mono (Nat.le_add_right T₀ (actingCount K M 4 2 X₀)) le_rfl
      rwa [← e1] at h8
  · -- the cost
    refine le_trans ?_ hN
    have hX : X₀ ≤ Xd := by
      have h3 : 1 * X₀ ≤ coneConst K M * X₀ := Nat.mul_le_mul_right X₀ (Nat.succ_le_succ (Nat.zero_le _))
      omega
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have hXd0 : (0 : ℝ) ≤ Xd := Nat.cast_nonneg _
    have hT0 : (0 : ℝ) ≤ T₀ := Nat.cast_nonneg _
    have hX' : (X₀ : ℝ) ≤ Xd := by exact_mod_cast hX
    set Y : ℝ := Xd + T₀ + Real.log (1 / ε) + 1 with hY
    have hY1 : 1 ≤ Y := by linarith
    have hXY : (X₀ : ℝ) ≤ Y := by linarith
    have hcount : ((actingCount K M 4 2 X₀ : ℕ) : ℝ) ≤ 4 * M * (1 + 2 * C₁) ^ 2 * Y ^ 3 := by
      unfold actingCount
      rw [← hC₁]
      push_cast
      calc (M : ℝ) * X₀ * (4 * (1 + 2 * (C₁ * X₀)) ^ 2) ≤ M * Y * (4 * (Y + 2 * (C₁ * Y)) ^ 2) := by gcongr
        _ = _ := by ring
    have hsum : (Xd : ℝ) + ((T₀ + actingCount K M 4 2 X₀ : ℕ) : ℝ) + Real.log (1 / ε) + 1 ≤
        (1 + 4 * M * (1 + 2 * C₁) ^ 2) * Y ^ 3 := by
      have h3 : Y ≤ Y ^ 3 := le_self_pow₀ hY1 (by norm_num)
      push_cast
      calc (Xd : ℝ) + (T₀ + (actingCount K M 4 2 X₀ : ℕ)) + Real.log (1 / ε) + 1
          = Y + (actingCount K M 4 2 X₀ : ℕ) := by rw [hY]; ring
        _ ≤ Y ^ 3 + 4 * M * (1 + 2 * C₁) ^ 2 * Y ^ 3 := add_le_add h3 hcount
        _ = _ := by ring
    calc C * ((Xd : ℝ) + ((T₀ + actingCount K M 4 2 X₀ : ℕ) : ℝ) + Real.log (1 / ε) + 1) ^ n
        ≤ C * ((1 + 4 * M * (1 + 2 * C₁) ^ 2) * Y ^ 3) ^ n := by gcongr
      _ = ((C * (1 + 4 * M * (1 + 2 * C₁) ^ 2) ^ n : ℕ) : ℝ) * Y ^ (3 * n) := by
          rw [mul_pow, ← pow_mul]; push_cast; ring

end SlowBlocks

/-! ### The gates of the framed list -/

namespace SlowGate

/-- **Framed gates**, as in `BlockGate.framed`. The unitary gates of the base length `ℓ` are synthesized
exactly, and this enters only the factor `F` of the depth. -/
theorem framed {L q K M ℓ d F T : ℕ} [NeZero L] [NeZero q] {c δ a : ℝ}
    {Ls Ls₂ : List (ℕ × List (Gate (Site L) q))} (h : PreparationList Site.dist K M ℓ c Ls)
    (hs : Ls₂.Sublist Ls) (hℓ : 1 ≤ ℓ) (hF : synthDepth q ((2 * (K * ℓ) + 1) ^ 2) ≤ F) {g : Gate (Site L) q}
    (hd : DiamLE g.supp d) (hg : SlowGate F T δ a g) :
    SlowGate F (T + 2 * ((M + 1) * (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2)) δ a
      (Gate.conj (frameGates ℓ Ls₂) g) := by
  classical
  have hcone : #(cone (frameGates ℓ Ls₂) g.supp) ≤ (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 := by
    refine card_le_of_diamLE ((hd.thicken (K * M * ℓ)).subset fun y hy => ?_)
    obtain ⟨z, hz, h₁⟩ := exists_dist_le_of_mem_cone Site.isDist h hs hy
    exact mem_thicken.mpr ⟨z, hz, by rwa [Site.dist_comm]⟩
  have hcount : (hit (frameGates ℓ Ls₂) g.supp).length ≤ M * (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 := by
    refine (length_hit_frameGates_le (fun p hp => h.disjoint p (hs.subset hp)) g.supp).trans
      (Nat.mul_le_mul ?_ hcone)
    exact (((hs.map Prod.fst).filter _).length_le).trans (count_len_le hℓ (h.sum_len ℓ le_rfl))
  set N := (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 with hN
  refine hg.conj_of_isUnitary (m := (2 * (K * ℓ) + 1) ^ 2) (fun g' hg' => isUnitary_of_mem_frameGates hg')
    (fun g' hg' => ?_) hF ?_ ?_
  · obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp ((hit_sublist _ _).subset hg')
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hgl
    have h₃ : p.1 = ℓ := (by simpa using h₂ : p.1 = ℓ ∧ g'.IsUnitary).1
    have h₄ := h.diam p (hs.subset hp) g' h₁
    rw [h₃] at h₄
    exact card_le_of_diamLE h₄
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hcount.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ M)))) _
  · refine hcone.trans ?_
    have h₁ : 1 * N ≤ (M + 1) * N := Nat.mul_le_mul_right _ (Nat.le_add_left 1 M)
    omega

end SlowGate

/-- **Blocks for the gates of a branch of the Gibbs state, with separate depth and work.** This is
`exists_blockGate_branch`, but the work and the number of spins are polynomial in `X₀` and in the cost `T` of
the inputs. The exact synthesis of the gates of the base length `ℓ` enters only the factor
`e^{O((K ℓ)²)}` of the depth. -/
theorem exists_slowGate_branch (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ M K k : ℕ) {C₁ c : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : 0 < c) : ∃ (C₀ C₂ : ℝ) (C N : ℕ), 1 ≤ C₀ ∧ 0 ≤ C₂ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {C' : ℕ} {c' c₁ : ℝ}, Facts C' c' G H → C' ≤ K → c₁ ≤ c' →
      ∀ {ℓ X₀ T : ℕ} {δ : ℝ} {Gs : List (List (Gate (Site L) q))}, 1 ≤ ℓ → ℓ ≤ X₀ → 0 ≤ δ →
      IsBranch k (K * ℓ) (Real.exp (-(c₁ * (ℓ * Real.log ℓ)))) Gs →
      (∀ j < G.p, ℓ < G.len j → G.len j ≤ X₀ → ∀ Z ∈ G.late j, H.term Z ≠ 0 →
        StepBlocks G H j Z T δ (Real.exp (C₁ * (1 + b))) ∧
        StepBlocks G H (j + 1) Z T δ (Real.exp (C₁ * (1 + b))) ∧
        DiffBlocks G H j Z T δ (Real.exp (-(c * (G.len j * Real.log (G.len j)))))) →
      ∀ p ∈ framedLayers ℓ (correctionList G H ℓ X₀ ++ Gs.map fun m => (ℓ, m)), ∀ g ∈ p.2,
        SlowGate (synthDepth q ((2 * (K * ℓ) + 1) ^ 2 + 1)) (C * (X₀ + T + 1) ^ N)
          (δ * Real.exp (C₂ * (1 + b) * X₀)) (Real.exp (-(min (c / 2) c₁ * (p.1 * Real.log p.1)))) g := by
  obtain ⟨C₀, C₂, C', N', hC₀, hC₂, h₁⟩ := exists_blockGate_lengthLayers q hq r₀ M hC₁ hc
  -- the work
  have key : PolyBound (fun p : ℕ × ℕ => p.1 + p.2) fun p => C' * (p.2 + p.1 + 1) ^ N' + 1 +
      ((2 * (K * p.1) + 1) ^ 2 + 1) +
      2 * ((2 * 256 + k + 1) * (2 * (K * p.1 + 2 * (K * (2 * 256 + k) * p.1)) + 1) ^ 2) := by
    have a₁ : PolyBound (fun p : ℕ × ℕ => p.1 + p.2) fun p => p.1 := .of_le fun p => Nat.le_add_right _ _
    have a₂ : PolyBound (fun p : ℕ × ℕ => p.1 + p.2) fun p => p.2 := .of_le fun p => Nat.le_add_left _ _
    exact ((((PolyBound.const C').mul (((a₂.add a₁).add (.const 1)).pow N')).add (.const 1)).add
      (((((PolyBound.const 2).mul ((PolyBound.const K).mul a₁)).add (.const 1)).pow 2).add (.const 1))).add
      ((PolyBound.const 2).mul ((PolyBound.const (2 * 256 + k + 1)).mul ((((PolyBound.const 2).mul
        (((PolyBound.const K).mul a₁).add ((PolyBound.const 2).mul
          ((PolyBound.const (K * (2 * 256 + k))).mul a₁)))).add (.const 1)).pow 2)))
  obtain ⟨C, N, key⟩ := key
  refine ⟨C₀, C₂, C, N, hC₀, hC₂, ?_⟩
  intro L _ b H G hM hs C'' c' c₁ hF hCK hcc ℓ X₀ T δ Gs hℓ hℓX hδ hGs hin p hp g hg
  have hLs := (hF.preparationList (ℓ := ℓ) (X₀ := X₀) hCK hcc).append_branch hGs
  have hb := H.strength_nonneg
  obtain ⟨p₀, hp₀, Ls₂, hs₂, e₁, m, hm, hweak, e₂⟩ := mem_framedLayers hp
  rw [e₂] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  have hdiam : DiamLE g₀.supp (K * p₀.1) := hLs.diam p₀ hp₀ g₀ (hm.subset hg₀)
  set S := synthDepth q ((2 * (K * ℓ) + 1) ^ 2 + 1) with hS
  have hS₁ : 1 ≤ S := one_le_synthDepth q _
  have hexp : ∀ {x : ℝ}, 0 ≤ x → x ≤ X₀ → Real.exp (C₂ * (1 + b) * x) ≤ Real.exp (C₂ * (1 + b) * X₀) :=
    fun _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by positivity))
  have hlog : 0 ≤ (p₀.1 : ℝ) * Real.log p₀.1 := by
    have h₂ : (1 : ℝ) ≤ p₀.1 := by exact_mod_cast hℓ.trans (hLs.le_len p₀ hp₀)
    exact mul_nonneg (by linarith) (Real.log_nonneg h₂)
  -- the gate before the conjugation
  obtain ⟨hlen, h₂⟩ : p₀.1 ≤ X₀ ∧ SlowGate S (C' * (T + X₀ + 1) ^ N' + 1 + ((2 * (K * X₀) + 1) ^ 2 + 1))
      (δ * Real.exp (C₂ * (1 + b) * X₀)) (Real.exp (-(min (c / 2) c₁ * (p₀.1 * Real.log p₀.1)))) g₀ := by
    rcases List.mem_append.mp hp₀ with hp₀ | hp₀
    · obtain ⟨j', hj', e₃, h₃⟩ := mem_stageList hp₀
      have hjX : cut G ℓ + j' < cut G X₀ := by omega
      have hjp : cut G ℓ + j' < G.p := hjX.trans_le (cut_le G X₀)
      have h₄ := len_le_of_lt_cut G (cut G ℓ + j') hjX
      have h₅ : ℓ < G.len (cut G ℓ + j') :=
        (lt_len_cut G (show cut G ℓ < G.p by omega)).trans_le (G.len_mono (Nat.le_add_right _ _))
      have h₆ := h₁ H G hM hs hjp hδ (hin _ hjp h₅ h₄) g₀ (List.mem_flatten.mpr ⟨_, h₃, hm.subset hg₀⟩)
      rw [← e₃] at h₄ h₆
      refine ⟨h₄, (SlowGate.of_blockGate hS₁ (h₆.mono_scale hq (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog))))).mono ?_ ?_⟩
      · exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) 1).trans
          (Nat.le_add_right _ _)
      · exact mul_le_mul_of_nonneg_left (hexp (Nat.cast_nonneg _) (Nat.cast_le.mpr h₄)) hδ
    · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hp₀
      have h₃ : g₀.size ≤ Real.exp (-(c₁ * (ℓ * Real.log ℓ))) :=
        (hLs.gates _ (List.mem_append_right _ hp₀) g₀ (hm.subset hg₀)).resolve_left (hweak g₀ hg₀)
      have h₄ : Real.exp (-(c₁ * (ℓ * Real.log ℓ))) ≤ Real.exp (-(min (c / 2) c₁ * (ℓ * Real.log ℓ))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog))
      refine ⟨hℓX, (SlowGate.of_size_le hq (card_le_of_diamLE hdiam) (le_of_eq hS.symm) (Real.exp_pos _)
        (h₃.trans h₄)).mono ?_ (by positivity)⟩
      have h₅ : (2 * (K * ℓ) + 1) ^ 2 ≤ (2 * (K * X₀) + 1) ^ 2 := by gcongr
      dsimp only
      omega
  -- the conjugation by the frame
  have h₃ := h₂.framed hLs hs₂ hℓ (synthDepth_mono (Nat.le_succ _)) (hdiam.mono (Nat.mul_le_mul_left K hlen))
  rw [e₁]
  refine h₃.mono ?_ le_rfl
  refine le_trans ?_ (key (X₀, T))
  dsimp only
  gcongr

end GibbsDepth
