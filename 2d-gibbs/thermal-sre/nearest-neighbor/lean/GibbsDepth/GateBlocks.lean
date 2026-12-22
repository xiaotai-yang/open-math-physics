import GibbsDepth.BlockGates
import GibbsDepth.LocalUpdatesEnsemble
import GibbsDepth.RegularAmplitude

/-!
# Blocks for the gates of the thermal list

The circuits for the phases of Section 20 use gates `g` such that `g - 1` and `g⁻¹ - 1` have blocks at a small
scale, `BlockGate` in `BlockGates.lean`. This file proves this for all gates of the framed list
`framedGates ℓ Ls`, where `Ls` consists of the thermal corrections with lengths between `ℓ` and `X₀` and of
the layers of a branch at the base length `ℓ`. The costs are polynomial, except for the exact synthesis of the
gates of the base length.

**The inputs.** The blocks for the time-ordered exponentials are hypotheses, for a single step and for a
single difference.
* `StepBlocks G H i Z T δ α`: the right step `V` that restores the term `Z` at the comparison level `i`, and
  its inverse, have blocks at the scale `α` on the region of the step.
* `DiffBlocks G H j Z T δ a`: the relative change `V_old⁻¹ V_new - 1` of this step between the levels `j` and
  `j + 1` has a block at the small scale `a`.
* `exists_inputs_of_synthesis`: both hold with exact synthesis, for `α = e^{C (1 + b)}` and
  `a = e^{-c r log r}`. Only the cost is exponential then.

**The results.**
* `exists_blockGate_lengthLayers`: the gates of the correction of length `r = G.len j` have blocks at the
  scale `e^{-(c / 2) r log r}`, with polynomial cost. The error `δ` of the inputs grows by the factor
  `e^{C (1 + b) r}`.
* `exists_blockGate_framed`: the same for all gates of the framed list, for any `PreparationList` of this
  form.
* `exists_blockGate_branch`: the same with the hypotheses of `exists_gibbs_circuit`.

**The calculus.** All errors are explicit, and the constants in the costs depend only on `q`.
* `NearBlock.mul`, `NearBlock.list_prod`, `NearBlock.exists_sum`, `NearBlock.conjTranspose`, `NearBlock.smul`,
  `NearBlock.mono_scale`: products, sums, adjoints, multiples, larger scales.
* `NearBlock.mono_region`: larger regions. `NearBlock.circuit_mul_mul`: products with circuits on both sides.
* `NearBlock.of_norm_le`, `BlockGate.of_size_le`: exact synthesis on few spins.
* `NearBlock.exists_prod_one_add`: `∏ (1 + A_i) - 1` has a block at the scale `(∑ a_i) e^{∑ a_i}`. It is
  written as one sum of `n` products, so the cost stays polynomial. `BlockGate.exists_group` is the version
  for groups of gates.
* `BlockGate.conj_of_isUnitary`, `BlockGate.framed`: conjugation by unitary gates, in particular by the frame.
  The scale and the error do not change.
* `GateBlocks.nearBlock_conj`: conjugation by gates with blocks at the scale `α`. For `n` gates the scale
  grows by the factor `α ^ (2 n)`.

**One correction**, `GateBlocks.blockGate_corr`. It is `N⁻¹ V_old⁻¹ V_new N` with the old steps `N` in its
cone, Eq. (92). There are `O(r)` of them, since their anchors are close to boundaries of the level `j`, see
`GateBlocks.length_late_le`. So the conjugation costs a factor `e^{C (1 + b) r}`, and this is absorbed by
`e^{-c r log r}` for `log s ≥ C (1 + b)`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace GibbsDepth
open Blocks WordPhase

universe u v

/-! ### Operators on larger regions -/

namespace GateBlocks
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

/-- The inclusion of a region into a larger one. -/
def incl {S S' : Finset V} (h : S ⊆ S') : S ↪ S' := Subtype.impEmbedding _ _ fun _ hx => h hx

theorem extendOp_subtype (S : Finset V) (M : Op S q) :
    extendOp (Function.Embedding.subtype (· ∈ S)) M = embed S M := by
  ext i j
  have e : univ.map (Function.Embedding.subtype (· ∈ S)) = S := by ext x; simp
  rw [extendOp_apply, embed_apply]
  exact WordPhase.ite_congr' (by rw [e]) rfl rfl

/-- **A larger region.** An operator supported on `S` is extended by the identity. -/
theorem restrict_of_subset [NeZero q] {S S' : Finset V} (h : S ⊆ S') {A : Op V q} (hA : SupportedOn S A) :
    restrict S' A = extendOp (incl h) (restrict S A) := by
  refine extendOp_injective (Function.Embedding.subtype (· ∈ S')) ?_
  rw [← extendOp_trans, extendOp_subtype, embed_restrict (hA.mono h),
    show (incl h).trans (Function.Embedding.subtype (· ∈ S')) = Function.Embedding.subtype (· ∈ S) from rfl,
    extendOp_subtype, embed_restrict hA]

theorem restrict_mul_left {S : Finset V} {A : Op V q} (hA : SupportedOn S A) (B : Op V q) :
    restrict S (A * B) = restrict S A * restrict S B := by
  conv_lhs => rw [← embed_restrict hA]
  rw [restrict_embed_mul]

theorem one_le_synthDepth (q n : ℕ) [NeZero q] : 1 ≤ synthDepth q n :=
  Nat.one_le_pow _ _ (Nat.mul_pos (by norm_num) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) 2))

/-- The error of a product of approximations, with all norms explicit. -/
theorem norm_list_prod_sub_le {ι : Type*} {f g : ι → Op V q} {a δ : ι → ℝ} {l : List ι}
    (hf : ∀ i ∈ l, ‖f i‖ ≤ a i) (hfg : ∀ i ∈ l, ‖f i - g i‖ ≤ δ i) :
    ‖(l.map g).prod‖ ≤ (l.map fun i => a i + δ i).prod ∧
      ‖(l.map f).prod - (l.map g).prod‖ ≤ (l.map fun i => a i + δ i).prod - (l.map a).prod := by
  induction l with
  | nil =>
    refine ⟨?_, by simp⟩
    simpa using GateCalculus.norm_one_le (V := V) (q := q)
  | cons i l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih (fun j hj => hf j (List.mem_cons_of_mem i hj))
      fun j hj => hfg j (List.mem_cons_of_mem i hj)
    have h₁ := hf i List.mem_cons_self
    have h₂ := hfg i List.mem_cons_self
    have h₃ : ‖g i‖ ≤ a i + δ i := by
      calc ‖g i‖ = ‖f i - (f i - g i)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f i‖ + ‖f i - g i‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add h₁ h₂
    have h₀ : 0 ≤ a i := (norm_nonneg _).trans h₁
    have hδ : 0 ≤ δ i := (norm_nonneg _).trans h₂
    simp only [List.map_cons, List.prod_cons]
    refine ⟨(norm_mul_le _ _).trans (mul_le_mul h₃ ih₁ (norm_nonneg _) (by linarith)), ?_⟩
    calc ‖f i * (l.map f).prod - g i * (l.map g).prod‖
        = ‖f i * ((l.map f).prod - (l.map g).prod) + (f i - g i) * (l.map g).prod‖ := by
          congr 1; rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ ≤ a i * ((l.map fun i => a i + δ i).prod - (l.map a).prod) +
          δ i * (l.map fun i => a i + δ i).prod :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul h₁ ih₂ (norm_nonneg _) h₀))
            ((norm_mul_le _ _).trans (mul_le_mul h₂ ih₁ (norm_nonneg _) hδ)))
      _ = _ := by ring

end GateBlocks

/-! ### Calculus for operators with blocks -/

namespace NearBlock
open GateBlocks
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {q : ℕ} [NeZero q]
  {T T₁ T₂ : ℕ} {δ δ₁ δ₂ a a' a₁ a₂ : ℝ} {A A₁ A₂ : Op V q}

theorem of_hasBlock (h : HasBlock T T a A) : NearBlock T 0 a A := ⟨A, h, by simp⟩

theorem error_nonneg (h : NearBlock T δ a A) : 0 ≤ δ := by
  obtain ⟨B, -, h⟩ := h
  exact (norm_nonneg _).trans h

/-- A small change of the operator is a part of the error. -/
theorem congr (h : NearBlock T δ₁ a A₁) (hA : ‖A₁ - A₂‖ ≤ δ₂) : NearBlock T (δ₁ + δ₂) a A₂ := by
  obtain ⟨B, h₁, h₂⟩ := h
  refine ⟨B, h₁, ?_⟩
  calc ‖B - A₂‖ = ‖(B - A₁) + (A₁ - A₂)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₂ hA)

theorem conjTranspose (h : NearBlock T δ a A) : NearBlock T δ a Aᴴ := by
  obtain ⟨B, h₁, h₂⟩ := h
  refine ⟨Bᴴ, h₁.conjTranspose, ?_⟩
  rw [← conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact h₂

theorem smul (h : NearBlock T δ a A) {c : ℂ} (hc : c ≠ 0) :
    NearBlock (T + 1) (‖c‖ * δ) (‖c‖ * a) (c • A) := by
  obtain ⟨B, h₁, h₂⟩ := h
  refine ⟨c • B, (h₁.smul hc).mono le_rfl (Nat.le_succ T), ?_⟩
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg c)

theorem neg (h : NearBlock T δ a A) : NearBlock (T + 1) δ a (-A) := by
  have h₁ := h.smul (c := -1) (by simp)
  simpa using h₁

/-- **Products of two operators.** The scales multiply, and so do the sums of scale and error. -/
theorem mul (h₁ : NearBlock T₁ δ₁ a₁ A₁) (h₂ : NearBlock T₂ δ₂ a₂ A₂) :
    NearBlock (T₁ + T₂) ((a₁ + δ₁) * (a₂ + δ₂) - a₁ * a₂) (a₁ * a₂) (A₁ * A₂) := by
  have hA := h₂.norm_le
  have hδ := h₁.error_nonneg
  obtain ⟨B₁, h₁, e₁⟩ := h₁
  obtain ⟨B₂, h₂, e₂⟩ := h₂
  refine ⟨B₁ * B₂, h₁.mul h₂, ?_⟩
  calc ‖B₁ * B₂ - A₁ * A₂‖ = ‖B₁ * (B₂ - A₂) + (B₁ - A₁) * A₂‖ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]; congr 1; abel
    _ ≤ a₁ * δ₂ + δ₁ * (a₂ + δ₂) := (norm_add_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_mul h₁.norm_le e₂ (norm_nonneg _) h₁.pos.le))
        ((norm_mul_le _ _).trans (mul_le_mul e₁ hA (norm_nonneg _) hδ)))
    _ = _ := by ring

/-- **Products of many operators.** Scales multiply, and costs add. -/
theorem list_prod {ι : Type*} {l : List ι} {B : ι → Op V q} {D : ι → ℕ} {η β : ι → ℝ}
    (h : ∀ i ∈ l, NearBlock (D i) (η i) (β i) (B i)) :
    NearBlock (l.map D).sum ((l.map fun i => β i + η i).prod - (l.map β).prod) (l.map β).prod
      (l.map B).prod := by
  classical
  choose! E h₁ h₂ using h
  exact ⟨(l.map E).prod, HasBlock.list_prod h₁,
    (norm_list_prod_sub_le (fun i hi => (h₁ i hi).norm_le) h₂).2⟩

/-- A larger scale. -/
theorem mono_scale (hq : 2 ≤ q) (h : NearBlock T δ a A) (ha : a ≤ a') : NearBlock (T + 1) δ a' A := by
  obtain ⟨B, h₁, h₂⟩ := h
  exact ⟨B, h₁.mono_scale hq ha, h₂⟩

theorem extend (h : NearBlock T δ a A) (e : V ↪ W) : NearBlock T δ a (extendOp e A) := by
  obtain ⟨B, h₁, h₂⟩ := h
  refine ⟨extendOp e B, h₁.extend e, ?_⟩
  rw [← map_sub, norm_extendOp]
  exact h₂

/-- **A larger region.** -/
theorem mono_region {S S' : Finset V} (h : NearBlock T δ a (restrict S A)) (hS : S ⊆ S')
    (hA : SupportedOn S A) : NearBlock T δ a (restrict S' A) := by
  rw [restrict_of_subset hS hA]
  exact h.extend _

/-- **Exact synthesis** on few spins. -/
theorem of_norm_le (hq : 2 ≤ q) (S : Finset V) (ha : 0 < a) (hA : ‖A‖ ≤ a) :
    NearBlock (synthDepth q (#S + 1)) 0 a (restrict S A) := by
  have h := HasBlock.of_norm_le hq (SupportedOn.univ (restrict S A)) ha ((norm_restrict_le S A).trans hA)
  rw [card_univ, Fintype.card_coe] at h
  exact of_hasBlock (h.mono le_rfl (one_le_synthDepth q _))

/-- An operator below the error has a trivial block, at every scale. -/
theorem of_norm_le_error (hq : 2 ≤ q) (ha : 0 < a) (hA : ‖A‖ ≤ δ) : NearBlock (synthDepth q 1) δ a A := by
  have h := HasBlock.of_norm_le hq (Z := ∅) (A := (0 : Op V q)) (supportedOn_zero _) ha (by simpa using ha.le)
  rw [card_empty, zero_add] at h
  exact ⟨0, h.mono le_rfl (one_le_synthDepth q _), by simpa using hA⟩

/-- **Conjugation by circuits** costs their depths. The scale and the error do not change. -/
theorem circuit_mul_mul (h : NearBlock T δ a A) {U U' : Op V q} {d d' : ℕ} (hU : FreeDepth d U)
    (hU' : FreeDepth d' U') : NearBlock (d + T + d') δ a (U * A * U') := by
  obtain ⟨B, h₁, h₂⟩ := h
  refine ⟨U * B * U', ((h₁.circuit_mul hU).mul_circuit hU').mono le_rfl (by omega), ?_⟩
  have e : U * B * U' - U * A * U' = U * (B - A) * U' := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  have n₁ := LocalProjection.norm_unitary_le_one hU.unitary
  have n₂ := LocalProjection.norm_unitary_le_one hU'.unitary
  calc ‖U * (B - A) * U'‖ ≤ ‖U‖ * ‖B - A‖ * ‖U'‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖B - A‖ * 1 := by gcongr
    _ ≤ δ := by rw [one_mul, mul_one]; exact h₂

end NearBlock

/-! ### Sums, and products of small changes -/

/-- **Sums.** The scale is the sum of the absolute coefficients times the scales, or any larger number, and
the errors add up in the same way. The cost is polynomial, with constants that depend only on `q`. -/
theorem NearBlock.exists_sum (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (ι : Type v) [Fintype ι] (T : ι → ℕ) (δ a : ι → ℝ) (A : ι → Op V q) (c : ι → ℂ) (α : ℝ),
    (∀ i, NearBlock (T i) (δ i) (a i) (A i)) → 0 < α → ∑ i, ‖c i‖ * a i ≤ α →
    NearBlock (C * (Fintype.card V + Fintype.card ι + ∑ i, T i + 1) ^ K) (∑ i, ‖c i‖ * δ i) α
      (∑ i, c i • A i) := by
  obtain ⟨C, K, h₁⟩ := HasBlock.sum_poly.{u, v} q hq
  refine ⟨C, K, fun V _ _ ι _ T δ a A c α h hα hc => ?_⟩
  choose B h₂ h₃ using h
  refine ⟨∑ i, c i • B i, h₁ V ι T a B c α h₂ hα hc, ?_⟩
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (h₃ i) (norm_nonneg _)

namespace GateBlocks

/-- `∏ (1 + x_i) - 1 = ∑_i x_i ∏_{k > i} (1 + x_k)`. -/
theorem prod_one_add_sub_one {R ι : Type*} [Ring R] (x : ι → R) (l : List ι) :
    (l.map fun i => 1 + x i).prod - 1 =
      ∑ i : Fin l.length, x (l.get i) * ((l.drop (i + 1)).map fun i => 1 + x i).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons]
    have e : ∑ i : Fin (j :: l).length,
          x ((j :: l).get i) * (((j :: l).drop (i + 1)).map fun i => 1 + x i).prod =
        x j * (l.map fun i => 1 + x i).prod +
          ∑ i : Fin l.length, x (l.get i) * ((l.drop (i + 1)).map fun i => 1 + x i).prod := by
      refine (Fin.sum_univ_succ fun i : Fin (l.length + 1) =>
        x ((j :: l).get i) * (((j :: l).drop (i + 1)).map fun i => 1 + x i).prod).trans ?_
      simp
    rw [e, ← ih]
    noncomm_ring

/-- **Products of small changes, exact blocks.** The product `∏ (1 + B_i) - 1` is one sum of `n` products, so
its cost is polynomial. The scale is `∏ (1 + a_i) - 1`, or any larger number. -/
theorem exists_hasBlock_prod (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (ι : Type v) (l : List ι) (B : ι → Op V q) (T n : ℕ) (a : ι → ℝ) (α : ℝ),
      (∀ i ∈ l, HasBlock T T (a i) (B i)) → l.length ≤ n → 0 < α → (l.map fun i => 1 + a i).prod - 1 ≤ α →
      HasBlock (C * (Fintype.card V + T + n + 1) ^ K) (C * (Fintype.card V + T + n + 1) ^ K) α
        ((l.map fun i => 1 + B i).prod - 1) := by
  obtain ⟨C₁, K₁, h₁⟩ := HasBlock.sum_poly.{u, 0} q hq
  let s : ℕ × ℕ × ℕ → ℕ := fun p => p.1 + p.2.1 + p.2.2
  let c₁ : ℕ × ℕ × ℕ → ℕ := fun p => C₁ * (p.1 + 2 + p.2.1 + 1) ^ K₁
  have key : PolyBound s fun p => C₁ * (p.1 + p.2.2 + p.2.2 * (p.2.1 + p.2.2 * c₁ p) + 1) ^ K₁ := by
    have a₁ : PolyBound s fun p => p.1 := .of_le fun p => by simp only [s]; omega
    have a₂ : PolyBound s fun p => p.2.1 := .of_le fun p => by simp only [s]; omega
    have a₃ : PolyBound s fun p => p.2.2 := .of_le fun p => by simp only [s]; omega
    have b₁ : PolyBound s c₁ :=
      (PolyBound.const C₁).mul ((((a₁.add (.const 2)).add a₂).add (.const 1)).pow K₁)
    exact (PolyBound.const C₁).mul ((((a₁.add a₃).add (a₃.mul (a₂.add (a₃.mul b₁)))).add (.const 1)).pow K₁)
  obtain ⟨C, K, key⟩ := key
  refine ⟨C, K, fun V _ _ ι l B T n a α h hn hα hα' => ?_⟩
  -- one factor
  have one : ∀ i ∈ l, HasBlock (c₁ (Fintype.card V, T, n)) (c₁ (Fintype.card V, T, n)) (1 + a i) (1 + B i) :=
    fun i hi => by
      have h₂ := h₁ V (Fin 2) ![0, T] ![1, a i] ![1, B i] (fun _ => 1) (1 + a i) (fun j => by
        fin_cases j
        · exact HasBlock.one
        · exact h i hi) (by have := (h i hi).pos; linarith) (by simp [Fin.sum_univ_two])
      simpa [Fin.sum_univ_two, c₁, add_assoc] using h₂
  -- one summand
  have term : ∀ i : Fin l.length, HasBlock (T + n * c₁ (Fintype.card V, T, n))
      (T + n * c₁ (Fintype.card V, T, n))
      (a (l.get i) * ((l.drop (i + 1)).map fun i => 1 + a i).prod)
      (B (l.get i) * ((l.drop (i + 1)).map fun i => 1 + B i).prod) := fun i => by
    have h₂ := HasBlock.list_prod (l := l.drop (i + 1)) (B := fun i => 1 + B i)
      (D := fun _ => c₁ (Fintype.card V, T, n)) (W := fun _ => c₁ (Fintype.card V, T, n))
      (β := fun i => 1 + a i)
      fun j hj => one j (List.mem_of_mem_drop hj)
    have h₃ := (h _ (List.get_mem l i)).mul h₂
    simp only [List.map_const', List.sum_replicate, List.length_drop, smul_eq_mul] at h₃
    refine h₃.mono ?_ ?_ <;>
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hn)) _
  have h₂ := h₁ V (Fin l.length) (fun _ => T + n * c₁ (Fintype.card V, T, n)) _ _ (fun _ => 1) α term hα (by
    simp only [norm_one, one_mul]
    rw [← prod_one_add_sub_one]; exact hα')
  simp only [one_smul, ← prod_one_add_sub_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h₂
  have h₃ : C₁ * (Fintype.card V + l.length + l.length * (T + n * c₁ (Fintype.card V, T, n)) + 1) ^ K₁ ≤
      C * (Fintype.card V + T + n + 1) ^ K := by
    refine le_trans ?_ (key (Fintype.card V, T, n))
    change _ ≤ C₁ * (Fintype.card V + n + n * (T + n * c₁ (Fintype.card V, T, n)) + 1) ^ K₁
    gcongr
  exact h₂.mono h₃ h₃

/-- Products of small changes with explicit bounds: `∏ (1 + a_i) - 1 ≤ (∑ a_i) e^{∑ a_i}`, and the same for
the change of the product if every `a_i` grows by `δ_i`. -/
theorem prod_sub_le {ι : Type*} {a δ : ι → ℝ} {l : List ι} (ha : ∀ i ∈ l, 0 ≤ a i) (hδ : ∀ i ∈ l, 0 ≤ δ i) :
    (l.map fun i => 1 + a i).prod - 1 ≤ (l.map a).sum * Real.exp (l.map a).sum ∧
      (l.map fun i => 1 + a i + δ i).prod - (l.map fun i => 1 + a i).prod ≤
        (l.map δ).sum * Real.exp (l.map fun i => a i + δ i).sum := by
  have h₁ : ∀ {x : ι → ℝ} {l : List ι}, (∀ i ∈ l, 0 ≤ x i) → 0 ≤ (l.map x).sum ∧
      0 ≤ (l.map fun i => 1 + x i).prod ∧
        (l.map fun i => 1 + x i).prod ≤ Real.exp (l.map x).sum := fun {x l} hx => by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih fun j hj => hx j (List.mem_cons_of_mem i hj)
      have h₀ := hx i List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      refine ⟨by linarith, mul_nonneg (by linarith) i₂, ?_⟩
      rw [Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (x i)]) i₃ i₂ (Real.exp_pos _).le
  constructor
  · obtain ⟨i₁, -, i₃⟩ := h₁ ha
    set S := (l.map a).sum
    -- `e^S - 1 ≤ S e^S`
    have h₂ := Real.add_one_le_exp (-S)
    have h₃ : Real.exp (-S) * Real.exp S = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos S]
  · induction l with
    | nil => simp
    | cons i l ih =>
      have ih := ih (fun j hj => ha j (List.mem_cons_of_mem i hj)) fun j hj =>
        hδ j (List.mem_cons_of_mem i hj)
      have a₀ := ha i List.mem_cons_self
      have d₀ := hδ i List.mem_cons_self
      obtain ⟨-, j₂, j₃⟩ := h₁ (x := fun i => a i + δ i) (l := l) fun j hj =>
        add_nonneg (ha j (List.mem_cons_of_mem i hj)) (hδ j (List.mem_cons_of_mem i hj))
      obtain ⟨k₁, -, -⟩ := h₁ (x := δ) (l := l) fun j hj => hδ j (List.mem_cons_of_mem i hj)
      simp only [← add_assoc] at j₂ j₃
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      set P := (l.map fun i => 1 + a i).prod
      set P' := (l.map fun i => 1 + a i + δ i).prod
      set D := (l.map δ).sum
      set E := Real.exp (l.map fun i => a i + δ i).sum
      have hE : 0 < E := Real.exp_pos _
      have h₂ : 1 + a i ≤ Real.exp (a i + δ i) := by linarith [Real.add_one_le_exp (a i + δ i)]
      have h₃ : 1 ≤ Real.exp (a i + δ i) := Real.one_le_exp (by linarith)
      rw [Real.exp_add]
      calc (1 + a i + δ i) * P' - (1 + a i) * P = (1 + a i) * (P' - P) + δ i * P' := by ring
        _ ≤ (1 + a i) * (D * E) + δ i * E :=
            add_le_add (mul_le_mul_of_nonneg_left ih (by linarith)) (mul_le_mul_of_nonneg_left j₃ d₀)
        _ ≤ Real.exp (a i + δ i) * (D * E) + δ i * (Real.exp (a i + δ i) * E) :=
            add_le_add (mul_le_mul_of_nonneg_right h₂ (by positivity))
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE.le h₃) d₀)
        _ = _ := by ring

theorem pow_succ_sub_le {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ) (n : ℕ) :
    (x + δ) ^ (n + 1) - x ^ (n + 1) ≤ (n + 1) * δ * (x + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : x ^ (n + 1) ≤ (x + δ) ^ (n + 1) := pow_le_pow_left₀ hx (by linarith) _
    have h₂ := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ x + δ)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hδ
    have e₁ : (x + δ) ^ (n + 1 + 1) = (x + δ) * (x + δ) ^ (n + 1) := by ring
    have e₂ : x ^ (n + 1 + 1) = x * x ^ (n + 1) := by ring
    have e₃ : (x + δ) * ((n + 1) * δ * (x + δ) ^ n) = (n + 1) * δ * (x + δ) ^ (n + 1) := by ring
    rw [e₃] at h₂
    rw [e₁, e₂]
    push_cast
    linarith

end GateBlocks

/-- **Products of small changes.** Let the operators `A_i` have blocks at the scales `a_i` up to the errors
`δ_i`. Then `∏ (1 + A_i) - 1` has a block at the scale `(∑ a_i) e^{∑ a_i}`, or at any larger scale, up to the
error `(∑ δ_i) e^{∑ (a_i + δ_i)}`. The cost is polynomial, with constants that depend only on `q`. -/
theorem NearBlock.exists_prod_one_add (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ (V : Type u) [Fintype V]
    [DecidableEq V] (ι : Type v) (l : List ι) (A : ι → Op V q) (T n : ℕ) (a δ : ι → ℝ) (α : ℝ),
      (∀ i ∈ l, NearBlock T (δ i) (a i) (A i)) → l.length ≤ n → 0 < α →
      (l.map a).sum * Real.exp (l.map a).sum ≤ α →
      NearBlock (C * (Fintype.card V + T + n + 1) ^ K)
        ((l.map δ).sum * Real.exp (l.map fun i => a i + δ i).sum) α ((l.map fun i => 1 + A i).prod - 1) := by
  obtain ⟨C, K, h₁⟩ := GateBlocks.exists_hasBlock_prod.{u, v} q hq
  refine ⟨C, K, fun V _ _ ι l A T n a δ α h hn hα hα' => ?_⟩
  obtain ⟨p₁, p₂⟩ := GateBlocks.prod_sub_le (l := l) (a := a) (δ := δ) (fun i hi => (h i hi).pos.le)
    fun i hi => (h i hi).error_nonneg
  classical
  choose! E h₂ h₃ using h
  refine ⟨(l.map fun i => 1 + E i).prod - 1, h₁ V ι l E T n a α h₂ hn hα (p₁.trans hα'), ?_⟩
  rw [sub_sub_sub_cancel_right]
  refine ((GateBlocks.norm_list_prod_sub_le (l := l) (f := fun i => 1 + E i) (g := fun i => 1 + A i)
    (a := fun i => 1 + a i) (δ := δ) (fun i hi => ?_) fun i hi => ?_).2).trans p₂
  · calc ‖1 + E i‖ ≤ ‖(1 : Op V q)‖ + ‖E i‖ := norm_add_le _ _
      _ ≤ 1 + a i := add_le_add GateCalculus.norm_one_le (h₂ i hi).norm_le
  · rw [add_sub_add_left_eq_sub]; exact h₃ i hi

/-! ### Gates with blocks -/

namespace GateBlocks
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

/-- A unitary on few spins of a region is a circuit on the region. -/
theorem freeDepth_restrict {S Z : Finset V} (hZ : Z ⊆ S) {U : Op V q} (hU : U ∈ unitary (Op V q))
    (hs : SupportedOn Z U) : FreeDepth (synthDepth q #Z) (restrict S U) := by
  rw [restrict_of_subset hZ hs]
  have h₁ : restrict Z U ∈ unitary (Op Z q) := by
    rw [← extendOp_mem_unitary_iff (Function.Embedding.subtype (· ∈ Z)), extendOp_subtype, embed_restrict hs]
    exact hU
  have h₂ := (freeDepthOn_of_unitary h₁ (SupportedOn.univ _)).along (incl hZ)
  rwa [card_univ, Fintype.card_coe] at h₂

theorem freeDepth_restrict_prod {S : Finset V} {m : ℕ} {l : List (Finset V × Op V q)}
    (h : ∀ p ∈ l, p.1 ⊆ S ∧ #p.1 ≤ m ∧ SupportedOn p.1 p.2 ∧ p.2 ∈ unitary (Op V q)) :
    FreeDepth (l.length * synthDepth q m) (restrict S (l.map Prod.snd).prod) := by
  induction l with
  | nil => simpa using FreeDepthOn.one _ 0
  | cons p l ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h p List.mem_cons_self
    rw [List.map_cons, List.prod_cons, restrict_mul_left (h₃.mono h₁), List.length_cons, Nat.succ_mul,
      add_comm]
    exact ((freeDepth_restrict h₁ h₄ h₃).mono_depth (synthDepth_mono h₂)).mul
      (ih fun p' hp' => h p' (List.mem_cons_of_mem p hp'))

/-- A product of unitary gates in a region is a circuit on the region. -/
theorem freeDepth_restrict_gprod {S : Finset V} {m : ℕ} {l : List (Gate V q)}
    (h : ∀ g ∈ l, g.supp ⊆ S ∧ #g.supp ≤ m ∧ g.IsUnitary) :
    FreeDepth (l.length * synthDepth q m) (restrict S (gprod l)) ∧
      FreeDepth (l.length * synthDepth q m) (restrict S (ginv l)) := by
  constructor
  · have h₁ := freeDepth_restrict_prod (S := S) (m := m) (l := l.map fun g => (g.supp, g.op)) fun p hp => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      exact ⟨(h g hg).1, (h g hg).2.1, g.supp_op, (h g hg).2.2⟩
    rwa [List.length_map, List.map_map] at h₁
  · have h₁ := freeDepth_restrict_prod (S := S) (m := m) (l := l.reverse.map fun g => (g.supp, g.inv))
      fun p hp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
        have hg := List.mem_reverse.mp hg
        exact ⟨(h g hg).1, (h g hg).2.1, g.supp_inv, (h g hg).2.2.symm⟩
    rwa [List.length_map, List.length_reverse, List.map_map] at h₁

end GateBlocks

namespace BlockGate
open GateBlocks
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q] {T T' m : ℕ} {δ a a' : ℝ} {g : Gate V q}
  {us l : List (Gate V q)} {S : Finset V}

/-- The changes as operators on a larger region. -/
theorem on_region (h : BlockGate T δ a g) (hS : g.supp ⊆ S) :
    NearBlock T δ a (restrict S (g.op - 1)) ∧ NearBlock T δ a (restrict S (g.inv - 1)) :=
  ⟨h.op.mono_region hS (g.supp_op.sub (SupportedOn.one _)),
    h.inv.mono_region hS (g.supp_inv.sub (SupportedOn.one _))⟩

/-- The adjoint gate. -/
theorem adj (h : BlockGate T δ a g) : BlockGate T δ a g.adj := by
  refine ⟨h.card_le, ?_, ?_⟩
  · have h₁ := h.op.conjTranspose
    rwa [← restrict_conjTranspose, conjTranspose_sub, conjTranspose_one] at h₁
  · have h₁ := h.inv.conjTranspose
    rwa [← restrict_conjTranspose, conjTranspose_sub, conjTranspose_one] at h₁

/-- A larger scale. -/
theorem mono_scale (hq : 2 ≤ q) (h : BlockGate T δ a g) (ha : a ≤ a') : BlockGate (T + 1) δ a' g :=
  ⟨h.card_le.trans (Nat.le_succ T), h.op.mono_scale hq ha, h.inv.mono_scale hq ha⟩

/-- **Exact synthesis.** A gate on at most `m` spins with small changes has exact blocks. -/
theorem of_norm_le (hq : 2 ≤ q) (hm : #g.supp ≤ m) (ha : 0 < a) (h₁ : ‖g.op - 1‖ ≤ a) (h₂ : ‖g.inv - 1‖ ≤ a) :
    BlockGate (synthDepth q (m + 1)) 0 a g := by
  have h₃ : m < synthDepth q (m + 1) := by
    refine (Nat.lt_succ_self m).trans (Nat.lt_pow_self ?_)
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h₄ : synthDepth q (#g.supp + 1) ≤ synthDepth q (m + 1) := synthDepth_mono (Nat.succ_le_succ hm)
  exact ⟨hm.trans h₃.le, (NearBlock.of_norm_le hq _ ha h₁).mono h₄ le_rfl,
    (NearBlock.of_norm_le hq _ ha h₂).mono h₄ le_rfl⟩

theorem of_size_le (hq : 2 ≤ q) (hm : #g.supp ≤ m) (ha : 0 < a) (h : g.size ≤ a) :
    BlockGate (synthDepth q (m + 1)) 0 a g := by
  have h₁ := norm_nonneg (g.op - 1)
  have h₂ := norm_nonneg (g.inv - 1)
  rw [Gate.size] at h
  exact of_norm_le hq hm ha (by linarith) (by linarith)

/-- A gate that differs from the identity by less than the error. -/
theorem of_size_le_error (hq : 2 ≤ q) (hT : #g.supp ≤ T) (hT' : synthDepth q 1 ≤ T) (ha : 0 < a)
    (h : g.size ≤ δ) : BlockGate T δ a g := by
  have h₁ := norm_nonneg (g.op - 1)
  have h₂ := norm_nonneg (g.inv - 1)
  rw [Gate.size] at h
  exact ⟨hT, (NearBlock.of_norm_le_error hq ha ((norm_restrict_le _ _).trans (by linarith))).mono hT' le_rfl,
    (NearBlock.of_norm_le_error hq ha ((norm_restrict_le _ _).trans (by linarith))).mono hT' le_rfl⟩

/-- **Conjugation by unitary gates.** Only the gates in the cone matter. They are synthesized exactly, and the
scale and the error do not change. -/
theorem conj_of_isUnitary (h : BlockGate T δ a g) (hU : ∀ g' ∈ us, g'.IsUnitary)
    (hm : ∀ g' ∈ hit us g.supp, #g'.supp ≤ m) (hT : T + 2 * ((hit us g.supp).length * synthDepth q m) ≤ T')
    (hc : #(cone us g.supp) ≤ T') : BlockGate T' δ a (Gate.conj us g) := by
  obtain ⟨c₁, c₂⟩ := freeDepth_restrict_gprod (S := cone us g.supp) (m := m) (l := hit us g.supp)
    fun g' hg' => ⟨supp_subset_cone hg', hm g' hg', hU g' ((hit_sublist us _).subset hg')⟩
  have s₁ : SupportedOn (cone us g.supp) (ginv (hit us g.supp)) :=
    supportedOn_ginv fun g' hg' => supp_subset_cone hg'
  have key : ∀ {A : Op V q}, SupportedOn g.supp A → NearBlock T δ a (restrict g.supp A) →
      NearBlock T' δ a (restrict (cone us g.supp) (ginv us * A * gprod us)) := fun {A} hA h₁ => by
    rw [conj_eq_hit us hA, restrict_mul_left (s₁.mul (hA.mono (subset_cone us _))), restrict_mul_left s₁]
    exact ((h₁.mono_region (subset_cone us _) hA).circuit_mul_mul c₂ c₁).mono (by omega) le_rfl
  refine ⟨hc, ?_, ?_⟩
  · rw [Gate.conj_op_sub_one]
    exact key (g.supp_op.sub (SupportedOn.one _)) h.op
  · rw [Gate.conj_inv_sub_one]
    exact key (g.supp_inv.sub (SupportedOn.one _)) h.inv

/-- **Groups of gates.** The product of at most `n` gates in a region, where the changes of the gate `g` have
blocks at the scale `a g` up to the error `δ g`. The changes of the product and of its inverse have blocks at
the scale `(∑ a g) e^{∑ a g}`, or at any larger scale, up to the error `(∑ δ g) e^{∑ (a g + δ g)}`. The cost
is polynomial, with constants that depend only on `q`. -/
theorem exists_group (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    {S : Finset V} {l : List (Gate V q)} (hl : ∀ g ∈ l, g.supp ⊆ S) {T n : ℕ} {a δ : Gate V q → ℝ} {α ε : ℝ},
      (∀ g ∈ l, BlockGate T (δ g) (a g) g) → #S ≤ T → l.length ≤ n → 0 < α →
      (l.map a).sum * Real.exp (l.map a).sum ≤ α →
      (l.map δ).sum * Real.exp (l.map fun g => a g + δ g).sum ≤ ε →
      BlockGate (C * (T + n + 1) ^ K) ε α (Gate.group S l hl) := by
  obtain ⟨C, K, h₁⟩ := NearBlock.exists_prod_one_add.{u, u} q hq
  refine ⟨C * 2 ^ K + 1, K + 1, fun {V} _ _ {S l} hl {T n a δ α ε} h hS hn hα hscale herr => ?_⟩
  have hcost : C * (Fintype.card S + T + n + 1) ^ K ≤ (C * 2 ^ K + 1) * (T + n + 1) ^ (K + 1) := by
    calc C * (Fintype.card S + T + n + 1) ^ K ≤ C * (2 * (T + n + 1)) ^ K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [Fintype.card_coe]; omega) K)
      _ = C * 2 ^ K * (T + n + 1) ^ K := by rw [mul_pow]; ring
      _ ≤ (C * 2 ^ K + 1) * (T + n + 1) ^ (K + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (by omega) (Nat.le_succ K))
  -- a product of operators that act in the region
  have key : ∀ {m : List (Gate V q)} {F : Gate V q → Op V q}, m.Perm l →
      (∀ g ∈ m, SupportedOn S (F g - 1) ∧ NearBlock T (δ g) (a g) (restrict S (F g - 1))) →
      NearBlock ((C * 2 ^ K + 1) * (T + n + 1) ^ (K + 1)) ε α
        (restrict S ((m.map F).prod - 1)) := fun {m F} hp hm => by
    have p₁ := (hp.map a).sum_eq
    have p₂ := (hp.map δ).sum_eq
    have p₃ := (hp.map fun g => a g + δ g).sum_eq
    have h₂ := h₁ S (Gate V q) m (fun g => restrict S (F g - 1)) T n a δ α (fun g hg => (hm g hg).2)
      (by rwa [hp.length_eq]) hα (by rwa [p₁])
    have e : restrict S ((m.map F).prod - 1) = (m.map fun g => 1 + restrict S (F g - 1)).prod - 1 := by
      rw [map_sub, restrict_one]
      congr 1
      clear h₂ hp p₁ p₂ p₃
      induction m with
      | nil => simp
      | cons g m ih =>
        have hg : SupportedOn S (F g) := by
          have := (hm g List.mem_cons_self).1.add (SupportedOn.one S)
          rwa [sub_add_cancel] at this
        rw [List.map_cons, List.prod_cons, restrict_mul_left hg,
          ih fun g' hg' => hm g' (List.mem_cons_of_mem g hg'), List.map_cons, List.prod_cons, map_sub,
          restrict_one, add_sub_cancel]
    rw [e]
    exact h₂.mono hcost (by rwa [p₂, p₃])
  refine ⟨?_, ?_, ?_⟩
  · refine hS.trans (le_trans (by rw [one_mul, pow_one]; omega : T ≤ 1 * (T + n + 1) ^ 1) ?_)
    exact Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 K))
  · exact key (F := Gate.op) (List.Perm.refl l) fun g hg =>
      ⟨(g.supp_op.sub (SupportedOn.one _)).mono (hl g hg), ((h g hg).on_region (hl g hg)).1⟩
  · exact key (F := Gate.inv) l.reverse_perm fun g hg => by
      have hg := List.mem_reverse.mp hg
      exact ⟨(g.supp_inv.sub (SupportedOn.one _)).mono (hl g hg), ((h g hg).on_region (hl g hg)).2⟩

/-- **Groups of gates with a common scale and a common error.** If `n (a + δ) ≤ 1`, the scale is `3 n a` and
the error is `3 n δ`. -/
theorem exists_group_uniform (q : ℕ) [NeZero q] (hq : 2 ≤ q) : ∃ C K : ℕ, ∀ {V : Type u} [Fintype V]
    [DecidableEq V] {S : Finset V} {l : List (Gate V q)} (hl : ∀ g ∈ l, g.supp ⊆ S) {T n : ℕ} {a δ : ℝ},
      (∀ g ∈ l, BlockGate T δ a g) → #S ≤ T → l.length ≤ n → 1 ≤ n → 0 < a → 0 ≤ δ → n * (a + δ) ≤ 1 →
      BlockGate (C * (T + n + 1) ^ K) (3 * n * δ) (3 * n * a) (Gate.group S l hl) := by
  obtain ⟨C, K, h₁⟩ := exists_group.{u} q hq
  refine ⟨C, K, fun {V} _ _ {S l} hl {T n a δ} h hS hn hn₁ ha hδ hsmall => ?_⟩
  have hn' : (l.length : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn₁
  have sum : ∀ x : ℝ, (l.map fun _ => x).sum = l.length * x := fun x => by
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have h₂ : ∀ {x y : ℝ}, 0 ≤ x → x ≤ a + δ → 0 ≤ y → l.length * y * Real.exp (l.length * x) ≤ 3 * n * y :=
    fun {x y} hx hx' hy => by
      have h₃ : l.length * x ≤ 1 := (mul_le_mul hn' hx' hx hn₀.le).trans hsmall
      have h₄ : Real.exp (l.length * x) ≤ 3 :=
        (Real.exp_le_exp.mpr h₃).trans (by linarith [Real.exp_one_lt_d9])
      calc l.length * y * Real.exp (l.length * x) ≤ n * y * 3 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hn' hy) h₄ (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  refine h₁ hl (a := fun _ => a) (δ := fun _ => δ) h hS hn (by positivity) ?_ ?_
  · rw [sum]; exact h₂ ha.le (by linarith) ha.le
  · rw [sum, sum]; exact h₂ (by linarith) le_rfl hδ

end BlockGate

open LocalProjection Restoration Scales LengthSteps

/-! ### Conjugation by the unitary frame -/

namespace GateBlocks

section Hit
variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem nonempty_of_mem_hit {l : List (Gate V q)} {Z : Finset V} {g : Gate V q} (h : g ∈ hit l Z) :
    g.supp.Nonempty := by
  induction l generalizing Z with
  | nil => simp at h
  | cons g' l ih =>
    by_cases hd : Disjoint g'.supp Z
    · rw [hit_cons_of_disjoint hd] at h; exact ih h
    · rw [hit_cons_of_not_disjoint hd] at h
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨x, hx, -⟩ := not_disjoint_iff.mp hd
        exact ⟨x, hx⟩
      · exact ih h

/-- **The number of frame gates in a cone.** Every layer contributes at most one gate for each spin of the
cone. -/
theorem length_hit_frameGates_le {ℓ : ℕ} {Ls : List (ℕ × List (Gate V q))} (h : ∀ p ∈ Ls, DisjointLayer p.2)
    (Z : Finset V) : (hit (frameGates ℓ Ls) Z).length ≤
      ((Ls.map Prod.fst).filter fun s => decide (s = ℓ)).length * #(cone (frameGates ℓ Ls) Z) := by
  classical
  set C := cone (frameGates ℓ Ls) Z with hC
  let P : Gate V q → Bool := fun g => decide (g.supp.Nonempty ∧ g.supp ⊆ C)
  have h₁ : (hit (frameGates ℓ Ls) Z).Sublist ((frameGates ℓ Ls).filter P) := by
    have h₂ := (hit_sublist (frameGates ℓ Ls) Z).filter P
    rwa [List.filter_eq_self.mpr fun g hg =>
      decide_eq_true ⟨nonempty_of_mem_hit hg, supp_subset_cone hg⟩] at h₂
  refine h₁.length_le.trans ?_
  clear h₁
  clear_value C
  clear hC
  induction Ls with
  | nil => simp [frameGates]
  | cons p Ls ih =>
    have ih := ih fun p' hp' => h p' (List.mem_cons_of_mem p hp')
    have e : frameGates ℓ (p :: Ls) =
        (p.2.filter fun g => decide (p.1 = ℓ ∧ g.IsUnitary)) ++ frameGates ℓ Ls := by
      simp only [frameGates, List.map_cons, List.flatten_cons]
    rw [e, List.filter_append, List.length_append, List.map_cons, List.filter_cons]
    by_cases hp : p.1 = ℓ
    · have h₂ : ((p.2.filter fun g => decide (p.1 = ℓ ∧ g.IsUnitary)).filter P).length ≤ #C := by
        refine length_le_card_of_pairwise_disjoint (S := Gate.supp)
          (((h p List.mem_cons_self).filter _).filter _) fun g hg => ?_
        obtain ⟨⟨x, hx⟩, h₃⟩ := of_decide_eq_true (List.mem_filter.mp hg).2
        exact not_disjoint_iff.mpr ⟨x, hx, h₃ hx⟩
      rw [if_pos (by simpa using hp), List.length_cons, Nat.succ_mul, add_comm]
      exact Nat.add_le_add ih h₂
    · have h₂ : p.2.filter (fun g => decide (p.1 = ℓ ∧ g.IsUnitary)) = [] :=
        List.filter_eq_nil_iff.mpr fun g _ => by simp [hp]
      rw [h₂, if_neg (by simpa using hp)]
      simpa using ih

end Hit

theorem card_le_of_diamLE {L d : ℕ} [NeZero L] {Z : Finset (Site L)} (h : DiamLE Z d) :
    #Z ≤ (2 * d + 1) ^ 2 := by
  obtain ⟨Z', h₁, h₂⟩ := h.exists_box
  exact (card_le_card h₂).trans h₁.card_le

end GateBlocks

open GateBlocks in
/-- **Framed gates.** Let `Ls` be a list of gates as in Section 20.1. A gate of diameter `d` is conjugated by
the unitary gates of the base length `ℓ` that act before it. These are gates of diameter `K ℓ`, and they are
synthesized exactly. At most `M` layers of them meet the cone, which has diameter at most `d + 2 K M ℓ`. The
scale and the error do not change. -/
theorem BlockGate.framed {L q K M ℓ d T : ℕ} [NeZero L] [NeZero q] {c δ a : ℝ}
    {Ls Ls₂ : List (ℕ × List (Gate (Site L) q))} (h : PreparationList Site.dist K M ℓ c Ls)
    (hs : Ls₂.Sublist Ls) (hℓ : 1 ≤ ℓ) {g : Gate (Site L) q} (hd : DiamLE g.supp d) (hg : BlockGate T δ a g) :
    BlockGate (T + 2 * ((M + 1) * (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 *
      synthDepth q ((2 * (K * ℓ) + 1) ^ 2))) δ a (Gate.conj (frameGates ℓ Ls₂) g) := by
  classical
  have hcone : #(cone (frameGates ℓ Ls₂) g.supp) ≤ (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 := by
    refine card_le_of_diamLE ((hd.thicken (K * M * ℓ)).subset fun y hy => ?_)
    obtain ⟨z, hz, h₁⟩ := exists_dist_le_of_mem_cone Site.isDist h hs hy
    exact mem_thicken.mpr ⟨z, hz, by rwa [Site.dist_comm]⟩
  have hcount : (hit (frameGates ℓ Ls₂) g.supp).length ≤ M * (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 := by
    refine (length_hit_frameGates_le (fun p hp => h.disjoint p (hs.subset hp)) g.supp).trans
      (Nat.mul_le_mul ?_ hcone)
    exact (((hs.map Prod.fst).filter _).length_le).trans (count_len_le hℓ (h.sum_len ℓ le_rfl))
  have hone := one_le_synthDepth q ((2 * (K * ℓ) + 1) ^ 2)
  set S := synthDepth q ((2 * (K * ℓ) + 1) ^ 2) with hS
  set N := (2 * (d + 2 * (K * M * ℓ)) + 1) ^ 2 with hN
  refine hg.conj_of_isUnitary (m := (2 * (K * ℓ) + 1) ^ 2) (fun g' hg' => isUnitary_of_mem_frameGates hg')
    (fun g' hg' => ?_) ?_ ?_
  · obtain ⟨l, hl, hgl⟩ := List.mem_flatten.mp ((hit_sublist _ _).subset hg')
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hgl
    have h₃ : p.1 = ℓ := (by simpa using h₂ : p.1 = ℓ ∧ g'.IsUnitary).1
    have h₄ := h.diam p (hs.subset hp) g' h₁
    rw [h₃] at h₄
    exact card_le_of_diamLE h₄
  · refine Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hcount.trans ?_))) _
    exact Nat.mul_le_mul_right _ (Nat.le_succ M)
  · calc #(cone (frameGates ℓ Ls₂) g.supp) ≤ 1 * N * 1 := by rw [one_mul, mul_one]; exact hcone
      _ ≤ (M + 1) * N * S := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left 1 M)) hone
      _ ≤ _ := by omega

/-! ### The number of terms near a region -/

namespace GateBlocks

/-- A bound for the number of sets of diameter `r₀` at a given site. -/
def setsAt (r₀ : ℕ) : ℕ := 2 ^ (2 * r₀ + 1) ^ 2

section Count
variable {L r₀ : ℕ} [NeZero L] (G : Scales L r₀)

omit G in
theorem card_terms_le {W : Finset (Site L)} {A : Finset (Finset (Site L))}
    (hA : ∀ Z ∈ A, Z.Nonempty ∧ DiamLE Z r₀ ∧ anchor Z ∈ W) : #A ≤ #W * setsAt r₀ := by
  classical
  have h₁ : A ⊆ W.biUnion fun x => ({y | Site.dist x y ≤ r₀} : Finset (Site L)).powerset := fun Z hZ => by
    obtain ⟨h₁, h₂, h₃⟩ := hA Z hZ
    exact mem_biUnion.mpr ⟨_, h₃, mem_powerset.mpr fun y hy =>
      (mem_filter_univ y).mpr (h₂ _ (anchor_mem h₁) y hy)⟩
  refine (card_le_card h₁).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ (setsAt r₀) fun x _ => ?_).trans (by rw [smul_eq_mul])))
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) (Site.card_ball_le x r₀)

/-- The number of the old steps in the cone of a correction is `O(r_j)`. -/
def coneCount (r₀ M r : ℕ) : ℕ := setsAt r₀ * (576 * r₀ * M ^ 5 * r)

/-- The number of the corrections in one group is `O(r_j ^ 2)`. -/
def blockCount (r₀ M r : ℕ) : ℕ := setsAt r₀ * (M ^ 2 * r) ^ 2

theorem length_late_le {j : ℕ} (hj : j + 1 ≤ G.p) (k : ℕ × ℕ) {m : List (Finset (Site L))}
    (hm : m.Sublist (G.late j)) (h : ∀ Y ∈ m, anchor Y ∈ G.zone (j + 1) k) :
    m.length ≤ coneCount r₀ G.M (G.len j) := by
  classical
  rw [← List.toFinset_card_of_nodup (hm.nodup (G.nodup_late j))]
  refine (card_terms_le (r₀ := r₀) (W := G.zone (j + 1) k ∩ G.strip j) fun Y hY => ?_).trans ?_
  · have hY := List.mem_toFinset.mp hY
    obtain ⟨h₁, h₂⟩ := G.mem_late.mp (hm.subset hY)
    obtain ⟨h₃, h₄⟩ := G.mem_order.mp h₁
    exact ⟨G.nonempty_of_lev_pos h₃, h₄, mem_inter.mpr ⟨h Y hY, G.anchor_mem_strip h₄ h₂⟩⟩
  · rw [mul_comm, coneCount]
    refine Nat.mul_le_mul_left _ ((G.card_strip_le (G.zone_diamLE (j + 1) k)).trans ?_)
    have h₁ := G.nearStrength_le zero_le_one hj
    rw [Scales.nearStrength, mul_one, one_mul] at h₁
    exact_mod_cast h₁

theorem length_block_le {j : ℕ} (hj : j + 1 ≤ G.p) (k : ℕ × (ℕ × ℕ)) :
    ((G.late j).filter fun Z => decide (G.block (j + 1) Z = k)).length ≤ blockCount r₀ G.M (G.len j) := by
  classical
  rw [← List.toFinset_card_of_nodup ((G.nodup_late j).filter _)]
  refine (card_terms_le (r₀ := r₀) (W := tile L (G.num (j + 1)) k.2) fun Y hY => ?_).trans ?_
  · obtain ⟨h₁, h₂⟩ := List.mem_filter.mp (List.mem_toFinset.mp hY)
    obtain ⟨h₃, h₄⟩ := G.mem_order.mp (G.mem_late.mp h₁).1
    exact ⟨G.nonempty_of_lev_pos h₃, h₄, mem_tile.mpr (congrArg Prod.snd (of_decide_eq_true h₂))⟩
  · rw [mul_comm, blockCount]
    exact Nat.mul_le_mul_left _ ((card_tile_le (G.num_pos _) _).trans
      (Nat.pow_le_pow_left (G.side_succ_le hj) 2))

theorem card_zone_le {j : ℕ} (hj : j + 1 ≤ G.p) (k : ℕ × ℕ) :
    #(G.zone (j + 1) k) ≤ (6 * (G.M ^ 2 * G.len j)) ^ 2 := by
  refine (card_le_of_diamLE (G.zone_diamLE (j + 1) k)).trans (Nat.pow_le_pow_left ?_ 2)
  have := G.side_succ_le hj
  omega

end Count

end GateBlocks

/-! ### The inputs for a single step and for a single difference -/

section Inputs
variable {L r₀ q : ℕ} [NeZero L] [NeZero q] {b : ℝ}

/-- **Input (S), for one step.** The right step that restores the term `Z` at the comparison level `i`, and
its inverse, have blocks at the scale `α` on the region of the step. These are time-ordered exponentials of
generators of norm `O(b)`, so one expects `α = e^{C (1 + b)}`. The results below use this for `i = j` and
`i = j + 1`, for the terms `Z` that are restored after the stage `j`. At the level `j + 1` they use only the
inverse. -/
def StepBlocks (G : Scales L r₀) (H : Interaction L q r₀ b) (i : ℕ) (Z : Finset (Site L)) (T : ℕ)
    (δ α : ℝ) : Prop :=
  NearBlock T δ α (restrict (G.region i Z) (G.stepGate H rapid_F i Z).op) ∧
    NearBlock T δ α (restrict (G.region i Z) (G.stepGate H rapid_F i Z).inv)

/-- **Input (D), for one difference.** The relative change `V_old⁻¹ V_new - 1` of the step that restores the
term `Z`, between the comparison levels `j` and `j + 1`, has a block at the small scale `a`. For `r = G.len j`
one expects `a = e^{-c r log r}`. The operator acts on the union of the two regions: the ball of the old step
can stick out of the tile of the new step. The inverse change is not needed as an input, see
`GateBlocks.nearBlock_diff`. -/
def DiffBlocks (G : Scales L r₀) (H : Interaction L q r₀ b) (j : ℕ) (Z : Finset (Site L)) (T : ℕ)
    (δ a : ℝ) : Prop :=
  NearBlock T δ a (restrict (G.region j Z ∪ G.region (j + 1) Z)
    ((G.stepGate H rapid_F j Z).inv * (G.stepGate H rapid_F (j + 1) Z).op - 1))

end Inputs

namespace GateBlocks

section Correction
variable {L r₀ q : ℕ} [NeZero L] [NeZero q] {b : ℝ} {G : Scales L r₀} {H : Interaction L q r₀ b} {i j T : ℕ}
  {Z : Finset (Site L)} {δ α a : ℝ}

omit [NeZero q] in
/-- The step of a vanishing term is the identity. -/
theorem stepGate_eq_one (h : H.term Z = 0) (i : ℕ) :
    (G.stepGate H rapid_F i Z).op = 1 ∧ (G.stepGate H rapid_F i Z).inv = 1 := by
  have h₁ : (G.stepGate H rapid_F i Z).op = 1 := by
    change prop (stepGen _ (G.ham H i Z) (H.term Z)) 1 = 1
    rw [h, RegularAmplitude.stepGen_zero, RegularAmplitude.prop_zero_gen]
  refine ⟨h₁, ?_⟩
  have h₂ := (G.stepGate H rapid_F i Z).op_inv
  rwa [h₁, Matrix.one_mul] at h₂

/-- The steps of vanishing terms have blocks as well. -/
theorem nearBlock_step (hq : 2 ≤ q) (hα : 1 ≤ α) (hδ : 0 ≤ δ) (h : H.term Z ≠ 0 → StepBlocks G H i Z T δ α) :
    NearBlock (T + 1) δ α (restrict (G.region i Z) (G.stepGate H rapid_F i Z).op) ∧
      NearBlock (T + 1) δ α (restrict (G.region i Z) (G.stepGate H rapid_F i Z).inv) := by
  by_cases h₀ : H.term Z = 0
  · obtain ⟨h₁, h₂⟩ := stepGate_eq_one (G := G) h₀ i
    have h₃ : NearBlock (T + 1) δ α (1 : Op (G.region i Z) q) :=
      ((NearBlock.of_hasBlock HasBlock.one).mono_scale hq hα).mono (by omega) hδ
    rw [h₁, h₂, restrict_one]
    exact ⟨h₃, h₃⟩
  · obtain ⟨h₁, h₂⟩ := h h₀
    exact ⟨h₁.mono (Nat.le_succ T) le_rfl, h₂.mono (Nat.le_succ T) le_rfl⟩

/-- **The relative change and its inverse.** With `X = V_old⁻¹ V_new - 1` one has
`V_new⁻¹ V_old - 1 = -V_new⁻¹ V_old X`, so the inverse change has a block as well. The scales and the errors
are written with the powers `α ^ 0` and `α ^ 2`, as in `nearBlock_conj`. -/
theorem nearBlock_diff (hq : 2 ≤ q) (hα : 1 ≤ α) (hδ : 0 ≤ δ) (ha : 0 < a)
    (h₁ : H.term Z ≠ 0 → StepBlocks G H j Z T δ α) (h₂ : H.term Z ≠ 0 → StepBlocks G H (j + 1) Z T δ α)
    (h₃ : H.term Z ≠ 0 → DiffBlocks G H j Z T δ a) :
    NearBlock (3 * T + synthDepth q 1 + 3) ((α + δ) ^ 0 * (a + δ) - α ^ 0 * a) (α ^ 0 * a)
        (restrict (G.region j Z ∪ G.region (j + 1) Z)
          (((G.stepGate H rapid_F j Z).symm.mul (G.stepGate H rapid_F (j + 1) Z)).op - 1)) ∧
      NearBlock (3 * T + synthDepth q 1 + 3) ((α + δ) ^ 2 * (a + δ) - α ^ 2 * a) (α ^ 2 * a)
        (restrict (G.region j Z ∪ G.region (j + 1) Z)
          (((G.stepGate H rapid_F j Z).symm.mul (G.stepGate H rapid_F (j + 1) Z)).inv - 1)) := by
  set V := G.stepGate H rapid_F j Z with hV
  set V' := G.stepGate H rapid_F (j + 1) Z with hV'
  set S := G.region j Z ∪ G.region (j + 1) Z with hS
  have s₁ : V.supp ⊆ S := subset_union_left
  have s₂ : V'.supp ⊆ S := subset_union_right
  have hX : NearBlock (T + synthDepth q 1) δ a (restrict S (V.inv * V'.op - 1)) := by
    by_cases h₀ : H.term Z = 0
    · have e : V.inv * V'.op - 1 = 0 := by
        rw [(stepGate_eq_one h₀ j).2, (stepGate_eq_one h₀ (j + 1)).1, Matrix.mul_one, sub_self]
      rw [e, map_zero]
      exact (NearBlock.of_norm_le_error hq ha (by rw [norm_zero]; exact hδ)).mono (Nat.le_add_left _ _) le_rfl
    · exact (h₃ h₀).mono (Nat.le_add_right _ _) le_rfl
  refine ⟨?_, ?_⟩
  · simpa using hX.mono (by omega : _ ≤ 3 * T + synthDepth q 1 + 3) le_rfl
  · have b₁ := (nearBlock_step hq hα hδ h₂).2.mono_region s₂ V'.supp_inv
    have b₂ := (nearBlock_step hq hα hδ h₁).1.mono_region s₁ V.supp_op
    have h₄ := ((b₁.mul b₂).mul hX).neg
    have e : (V.symm.mul V').inv - 1 = -(V'.inv * V.op * (V.inv * V'.op - 1)) := by
      change V'.inv * V.op - 1 = _
      have h₅ : V'.inv * V.op * (V.inv * V'.op) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.op, V.op_inv, Matrix.one_mul, V'.inv_op]
      rw [Matrix.mul_sub, h₅, Matrix.mul_one, neg_sub]
    rw [e, map_neg, restrict_mul_left ((V'.supp_inv.mono s₂).mul (V.supp_op.mono s₁)),
      restrict_mul_left (V'.supp_inv.mono s₂)]
    have e₁ : (α * α + ((α + δ) * (α + δ) - α * α)) * (a + δ) - α * α * a =
        (α + δ) ^ 2 * (a + δ) - α ^ 2 * a := by ring
    have e₂ : α * α * a = α ^ 2 * a := by ring
    rw [e₁, e₂] at h₄
    exact h₄.mono (by omega) le_rfl

/-- **Conjugation by gates with blocks.** For `n` gates with blocks at the scale `α` the scale grows by
`α ^ (2 n)`. -/
theorem nearBlock_conj {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V} {m : List (Gate V q)} {k T' : ℕ}
    {A : Op V q}
    (hm : ∀ g ∈ m, g.supp ⊆ S ∧ NearBlock T δ α (restrict S g.op) ∧ NearBlock T δ α (restrict S g.inv))
    (h : NearBlock T' ((α + δ) ^ k * (a + δ) - α ^ k * a) (α ^ k * a) (restrict S A)) (hA : SupportedOn S A) :
    NearBlock (2 * (m.length * T) + T') ((α + δ) ^ (2 * m.length + k) * (a + δ) - α ^ (2 * m.length + k) * a)
      (α ^ (2 * m.length + k) * a) (restrict S (ginv m * A * gprod m)) := by
  have key : ∀ {l : List (Op V q)}, (∀ B ∈ l, SupportedOn S B ∧ NearBlock T δ α (restrict S B)) →
      SupportedOn S l.prod ∧ NearBlock (l.length * T) ((α + δ) ^ l.length - α ^ l.length) (α ^ l.length)
        (restrict S l.prod) := fun {l} hl => by
    have h₁ := NearBlock.list_prod (l := l) (B := fun B => restrict S B) (D := fun _ => T) (η := fun _ => δ)
      (β := fun _ => α) fun B hB => (hl B hB).2
    have h₂ : SupportedOn S l.prod ∧ (l.map fun B => restrict S B).prod = restrict S l.prod := by
      clear h₁
      induction l with
      | nil => exact ⟨SupportedOn.one S, by simp⟩
      | cons B l ih =>
        obtain ⟨h₃, h₄⟩ := ih fun B' hB' => hl B' (List.mem_cons_of_mem B hB')
        have h₅ := (hl B List.mem_cons_self).1
        exact ⟨by rw [List.prod_cons]; exact h₅.mul h₃,
          by rw [List.map_cons, List.prod_cons, List.prod_cons, h₄, restrict_mul_left h₅]⟩
    simp only [List.map_const', List.prod_replicate, List.sum_replicate, smul_eq_mul, h₂.2] at h₁
    exact ⟨h₂.1, h₁⟩
  obtain ⟨s₁, b₁⟩ := key (l := m.map Gate.op) fun B hB => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hB
    exact ⟨g.supp_op.mono (hm g hg).1, (hm g hg).2.1⟩
  obtain ⟨s₂, b₂⟩ := key (l := m.reverse.map Gate.inv) fun B hB => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hB
    have hg := List.mem_reverse.mp hg
    exact ⟨g.supp_inv.mono (hm g hg).1, (hm g hg).2.2⟩
  rw [List.length_map] at b₁
  rw [List.length_map, List.length_reverse] at b₂
  have h₁ := (b₂.mul h).mul b₁
  have e₁ : (α ^ m.length * (α ^ k * a) + ((α ^ m.length + ((α + δ) ^ m.length - α ^ m.length)) *
      (α ^ k * a + ((α + δ) ^ k * (a + δ) - α ^ k * a)) - α ^ m.length * (α ^ k * a))) *
      (α ^ m.length + ((α + δ) ^ m.length - α ^ m.length)) - α ^ m.length * (α ^ k * a) * α ^ m.length =
      (α + δ) ^ (2 * m.length + k) * (a + δ) - α ^ (2 * m.length + k) * a := by
    rw [pow_add, pow_add, two_mul, pow_add, pow_add]; ring
  have e₂ : α ^ m.length * (α ^ k * a) * α ^ m.length = α ^ (2 * m.length + k) * a := by
    rw [pow_add, two_mul, pow_add]; ring
  rw [e₁, e₂] at h₁
  change NearBlock _ _ _ (restrict S ((m.reverse.map Gate.inv).prod * A * (m.map Gate.op).prod))
  rw [restrict_mul_left (s₂.mul hA), restrict_mul_left s₂]
  exact h₁.mono (by omega) le_rfl

/-- A common bound for the errors. -/
theorem error_le {k k₀ : ℕ} (hk : k ≤ k₀) (hα : 1 ≤ α) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ha₁ : a ≤ 1) :
    (α + δ) ^ k * (a + δ) - α ^ k * a ≤ (k₀ + 1) * δ * (2 * α) ^ k₀ := by
  have ht : 1 ≤ α + δ := by linarith
  have h₁ : (α + δ) ^ k - α ^ k ≤ k * δ * (α + δ) ^ k := by
    rcases k with _ | k
    · simp
    · refine (pow_succ_sub_le (by linarith) hδ k).trans ?_
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (Nat.le_succ k)) (by positivity)
  have h₂ : 0 ≤ (α + δ) ^ k - α ^ k := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k)
  have h₃ : (α + δ) ^ k ≤ (2 * α) ^ k₀ :=
    (pow_le_pow_left₀ (by linarith) (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk)
  have hk' : (k : ℝ) ≤ k₀ := Nat.cast_le.mpr hk
  have h₄ : 0 ≤ (α + δ) ^ k := by positivity
  calc (α + δ) ^ k * (a + δ) - α ^ k * a = a * ((α + δ) ^ k - α ^ k) + δ * (α + δ) ^ k := by ring
    _ ≤ 1 * (k * δ * (α + δ) ^ k) + δ * (α + δ) ^ k :=
        add_le_add (mul_le_mul ha₁ h₁ h₂ zero_le_one) le_rfl
    _ = (k + 1) * δ * (α + δ) ^ k := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hδ) h₃ h₄ (by positivity)

/-- The cost of one correction with at most `n` old steps in its cone, in a region of at most `N` sites. -/
def corrCost (q T n N : ℕ) : ℕ := (2 * n + 3) * (T + 1) + synthDepth q 1 + N + 1

/-- **One correction**, Eq. (92). The relative change of the step is conjugated by the old steps in its cone.
There are at most `n = O(r_j)` of them, so the scale grows at most by `α ^ (2 n + 2)`. -/
theorem blockGate_corr (hq : 2 ≤ q) (hj : j + 1 ≤ G.p) (hZ : Z ∈ G.late j) (hα : 1 ≤ α) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1) (ha : 0 < a) (ha₁ : a ≤ 1) (h₁ : ∀ Y ∈ G.late j, H.term Y ≠ 0 → StepBlocks G H j Y T δ α)
    (h₂ : H.term Z ≠ 0 → StepBlocks G H (j + 1) Z T δ α) (h₃ : H.term Z ≠ 0 → DiffBlocks G H j Z T δ a) :
    BlockGate (corrCost q T (coneCount r₀ G.M (G.len j)) ((6 * (G.M ^ 2 * G.len j)) ^ 2))
      ((2 * coneCount r₀ G.M (G.len j) + 3) * δ * (2 * α) ^ (2 * coneCount r₀ G.M (G.len j) + 2))
      (α ^ (2 * coneCount r₀ G.M (G.len j) + 2) * a) (G.corr H rapid_F j Z) := by
  set n₀ := coneCount r₀ G.M (G.len j) with hn₀
  set D := (G.stepGate H rapid_F j Z).symm.mul (G.stepGate H rapid_F (j + 1) Z) with hD
  set N := (after (G.late j) Z).map (G.stepGate H rapid_F j) with hN
  have hc : (G.corr H rapid_F j Z).supp = cone N D.supp := rfl
  have hzone := G.corr_supp_subset H rapid_F hj hZ
  -- the old steps in the cone
  obtain ⟨m, hm, hmN⟩ := List.sublist_map_iff.mp (hit_sublist N D.supp)
  have hm' := hm.trans (after_sublist _ _)
  have hcone : ∀ Y ∈ m, G.region j Y ⊆ cone N D.supp := fun Y hY =>
    supp_subset_cone (g := G.stepGate H rapid_F j Y) (by rw [hmN]; exact List.mem_map_of_mem hY)
  have hlen : m.length ≤ n₀ := by
    refine length_late_le G hj (G.block (j + 1) Z).2 hm' fun Y hY => hzone (hcone Y hY ?_)
    rw [G.region_of_lt (G.mem_late.mp (hm'.subset hY)).2, mem_ball, Site.dist_self]
    exact Nat.zero_le _
  have hgates : ∀ g ∈ m.map (G.stepGate H rapid_F j), g.supp ⊆ cone N D.supp ∧
      NearBlock (T + 1) δ α (restrict (cone N D.supp) g.op) ∧
        NearBlock (T + 1) δ α (restrict (cone N D.supp) g.inv) := fun g hg => by
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hg
    obtain ⟨b₁, b₂⟩ := nearBlock_step hq hα hδ (h₁ Y (hm'.subset hY))
    exact ⟨hcone Y hY, b₁.mono_region (hcone Y hY) (G.stepGate H rapid_F j Y).supp_op,
      b₂.mono_region (hcone Y hY) (G.stepGate H rapid_F j Y).supp_inv⟩
  obtain ⟨x₁, x₂⟩ := nearBlock_diff hq hα hδ ha (h₁ Z hZ) h₂ h₃
  -- a common scale and a common error
  have key : ∀ {k : ℕ} {A : Op (Site L) q}, k ≤ 2 → SupportedOn D.supp A →
      NearBlock (3 * T + synthDepth q 1 + 3) ((α + δ) ^ k * (a + δ) - α ^ k * a) (α ^ k * a)
        (restrict D.supp A) →
      NearBlock (corrCost q T n₀ ((6 * (G.M ^ 2 * G.len j)) ^ 2)) ((2 * n₀ + 3) * δ * (2 * α) ^ (2 * n₀ + 2))
        (α ^ (2 * n₀ + 2) * a) (restrict (cone N D.supp) (ginv N * A * gprod N)) := fun {k A} hk hA h => by
    rw [conj_eq_hit N hA, hmN]
    have h₄ := nearBlock_conj hgates (h.mono_region (subset_cone N _) hA) (hA.mono (subset_cone N _))
    rw [List.length_map] at h₄
    have hk' : 2 * m.length + k ≤ 2 * n₀ + 2 := by omega
    have h₅ := h₄.mono_scale hq (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hα hk') ha.le)
    refine h₅.mono ?_ ((error_le hk' hα hδ hδ₁ ha₁).trans (le_of_eq (by push_cast; ring)))
    have h₆ : m.length * (T + 1) ≤ n₀ * (T + 1) := Nat.mul_le_mul_right _ hlen
    have e : (2 * n₀ + 3) * (T + 1) = 2 * (n₀ * (T + 1)) + 3 * T + 3 := by ring
    rw [corrCost, e]
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine (card_le_card hzone).trans ((card_zone_le G hj _).trans ?_)
    rw [corrCost]; omega
  · rw [Scales.corr, Gate.conj_op_sub_one]
    exact key (Nat.zero_le 2) (D.supp_op.sub (SupportedOn.one _)) x₁
  · rw [Scales.corr, Gate.conj_inv_sub_one]
    exact key le_rfl (D.supp_inv.sub (SupportedOn.one _)) x₂

end Correction

theorem one_le_setsAt (r₀ : ℕ) : 1 ≤ setsAt r₀ := Nat.one_le_two_pow

/-- The number of the old steps and of the corrections as multiples of `r` and `r ^ 2`. -/
theorem counts_eq (r₀ M r : ℕ) : ((coneCount r₀ M r : ℕ) : ℝ) = setsAt r₀ * (576 * r₀ * M ^ 5) * r ∧
    ((blockCount r₀ M r : ℕ) : ℝ) = setsAt r₀ * M ^ 4 * (r : ℝ) ^ 2 := by
  constructor
  · rw [coneCount]; push_cast; ring
  · rw [blockCount]; push_cast; ring

/-- **The scale of a group.** The number of the corrections and the conjugation by the old steps are absorbed
by `e^{-(c / 2) r log r}`. -/
theorem scale_small {C₁ c κ₀ κ₁ C₀ b r : ℝ} (hC₁ : 0 ≤ C₁) (hc : 0 < c) (hκ₀ : 0 ≤ κ₀) (hκ₁ : 0 ≤ κ₁)
    (hC₀ : 1 ≤ C₀) (hb : 0 ≤ b) (hr : 0 < r) (hlog : C₀ * (1 + b) ≤ Real.log r)
    (h : 3 * κ₁ + 2 + (2 * κ₀ + 2) * C₁ ≤ c / 8 * C₀) {n : ℕ} (hn : (n : ℝ) = 2 * (κ₀ * r) + 2) :
    3 * (κ₁ * r ^ 2) * (Real.exp (C₁ * (1 + b)) ^ n * Real.exp (-(c * (r * Real.log r)))) ≤
      Real.exp (-(c / 2 * (r * Real.log r))) := by
  have h₀ : 0 ≤ (2 * κ₀ + 2) * C₁ := by positivity
  obtain ⟨k₁, -, -, -, -⟩ := le_mul_log hC₀ hb hr hlog (ε := c / 8) (by positivity) (K := 3 * κ₁)
    (by linarith)
  obtain ⟨-, -, -, k₂, -⟩ := le_mul_log hC₀ hb hr hlog (ε := c / 8) (by positivity) (K := 2) (by linarith)
  obtain ⟨-, -, k₃, -, -⟩ := le_mul_log hC₀ hb hr hlog (ε := c / 8) (by positivity) (K := (2 * κ₀ + 2) * C₁)
    (by linarith)
  have hr₁ : 1 ≤ Real.log r := by nlinarith
  have hr₂ : 1 ≤ r := hr₁.trans ((Real.log_le_sub_one_of_pos hr).trans (by linarith))
  have k₄ : (2 * κ₀ + 2) * C₁ * r ≤ c / 8 * (r * Real.log r) := by
    have h₁ : (2 * κ₀ + 2) * C₁ ≤ c / 8 * Real.log r := by
      have h₂ : c / 8 * C₀ ≤ c / 8 * Real.log r := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    calc (2 * κ₀ + 2) * C₁ * r ≤ c / 8 * Real.log r * r := mul_le_mul_of_nonneg_right h₁ hr.le
      _ = _ := by ring
  have e₁ : 3 * (κ₁ * r ^ 2) ≤ Real.exp (3 * κ₁ + 2 * Real.log r) := by
    rw [Real.exp_add, two_mul (Real.log r), Real.exp_add, Real.exp_log hr]
    have := Real.add_one_le_exp (3 * κ₁)
    nlinarith [sq_nonneg r]
  have e₂ : (n : ℝ) * (C₁ * (1 + b)) ≤ (2 * κ₀ + 2) * C₁ * r + (2 * κ₀ + 2) * C₁ * (b * r) := by
    rw [hn]
    have h₁ : 2 * (κ₀ * r) + 2 ≤ (2 * κ₀ + 2) * r := by linarith
    calc (2 * (κ₀ * r) + 2) * (C₁ * (1 + b)) ≤ (2 * κ₀ + 2) * r * (C₁ * (1 + b)) :=
          mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by ring
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right e₁ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

/-- **The error of a group.** The loss is `e^{C (1 + b) r}`. -/
theorem error_small {C₁ κ₀ κ₁ b r δ : ℝ} (hC₁ : 0 ≤ C₁) (hκ₀ : 0 ≤ κ₀) (hκ₁ : 0 ≤ κ₁) (hb : 0 ≤ b)
    (hr : 1 ≤ r) (hδ : 0 ≤ δ) {n : ℕ} (hn : (n : ℝ) = 2 * (κ₀ * r) + 2) :
    3 * (κ₁ * r ^ 2) * ((2 * (κ₀ * r) + 3) * δ * (2 * Real.exp (C₁ * (1 + b))) ^ n) ≤
      δ * Real.exp ((3 * κ₁ + 2 * κ₀ + 5 + (2 * κ₀ + 2) * (1 + C₁)) * (1 + b) * r) := by
  have e₁ : 3 * κ₁ ≤ Real.exp (3 * κ₁) := by linarith [Real.add_one_le_exp (3 * κ₁)]
  have e₂ : r ^ 2 ≤ Real.exp (2 * r) := by
    rw [two_mul, Real.exp_add, pow_two]
    have : r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    exact mul_le_mul this this (by linarith) (Real.exp_pos _).le
  have e₃ : 2 * (κ₀ * r) + 3 ≤ Real.exp (2 * (κ₀ * r) + 3) := by
    linarith [Real.add_one_le_exp (2 * (κ₀ * r) + 3)]
  have e₄ : (2 * Real.exp (C₁ * (1 + b))) ^ n ≤ Real.exp ((2 * κ₀ + 2) * r * (1 + C₁ * (1 + b))) := by
    have h₁ : 2 * Real.exp (C₁ * (1 + b)) ≤ Real.exp (1 + C₁ * (1 + b)) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (by positivity) h₁ n).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, hn]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have hy : 1 ≤ (1 + b) * r := one_le_mul_of_one_le_of_one_le (by linarith) hr
  have hy' : r ≤ (1 + b) * r := le_mul_of_one_le_left (by linarith) (by linarith)
  calc _ = δ * (3 * κ₁ * r ^ 2 * (2 * (κ₀ * r) + 3) * (2 * Real.exp (C₁ * (1 + b))) ^ n) := by ring
    _ ≤ δ * (Real.exp (3 * κ₁) * Real.exp (2 * r) * Real.exp (2 * (κ₀ * r) + 3) *
          Real.exp ((2 * κ₀ + 2) * r * (1 + C₁ * (1 + b)))) := by gcongr
    _ ≤ _ := by
        simp only [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ
        have h₁ : 3 * κ₁ ≤ 3 * κ₁ * ((1 + b) * r) := le_mul_of_one_le_right (by positivity) hy
        have h₂ : 2 * (κ₀ * r) ≤ 2 * κ₀ * ((1 + b) * r) := by nlinarith
        have h₃ : (2 * κ₀ + 2) * r ≤ (2 * κ₀ + 2) * ((1 + b) * r) :=
          mul_le_mul_of_nonneg_left hy' (by positivity)
        have e : (3 * κ₁ + 2 * κ₀ + 5 + (2 * κ₀ + 2) * (1 + C₁)) * (1 + b) * r =
            3 * κ₁ * ((1 + b) * r) + 2 * κ₀ * ((1 + b) * r) + 5 * ((1 + b) * r) +
              ((2 * κ₀ + 2) * ((1 + b) * r) + (2 * κ₀ + 2) * r * (C₁ * (1 + b))) := by ring
        rw [e]
        linarith

end GateBlocks

open GateBlocks in
/-- **The gates of the thermal corrections.** Suppose that the steps at the comparison levels `j` and `j + 1`
have blocks at the scale `e^{C₁ (1 + b)}`, and the relative changes have blocks at the scale `e^{-c r log r}`,
`r = G.len j`, up to the error `δ`. If `log s ≥ C₀ (1 + b)`, then every gate of `lengthLayers H j` has blocks
at the scale `e^{-(c / 2) r log r}`. The cost is polynomial in `r` and in the cost `T` of the inputs, and the
error is `δ e^{C₂ (1 + b) r}`. The constants depend on the range, the ratio `M`, `q`, `C₁` and `c`. -/
theorem exists_blockGate_lengthLayers (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ M : ℕ) {C₁ c : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : 0 < c) : ∃ (C₀ C₂ : ℝ) (C K : ℕ), 1 ≤ C₀ ∧ 0 ≤ C₂ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {j T : ℕ} {δ : ℝ}, j < G.p → 0 ≤ δ →
      (∀ Z ∈ G.late j, H.term Z ≠ 0 → StepBlocks G H j Z T δ (Real.exp (C₁ * (1 + b))) ∧
        StepBlocks G H (j + 1) Z T δ (Real.exp (C₁ * (1 + b))) ∧
        DiffBlocks G H j Z T δ (Real.exp (-(c * (G.len j * Real.log (G.len j)))))) →
      ∀ g ∈ (G.lengthLayers H j).flatten, BlockGate (C * (T + G.len j + 1) ^ K)
        (δ * Real.exp (C₂ * (1 + b) * G.len j)) (Real.exp (-(c / 2 * (G.len j * Real.log (G.len j))))) g := by
  obtain ⟨Cg, Kg, hgroup⟩ := BlockGate.exists_group_uniform.{0} q hq
  obtain ⟨Cs, hCs, hsize⟩ := correction_size r₀ M
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = setsAt r₀ * (576 * r₀ * M ^ 5) := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = setsAt r₀ * M ^ 4 := ⟨_, rfl⟩
  have k₀ : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  have k₁ : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  -- the cost
  let s : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let T₁ : ℕ × ℕ → ℕ := fun p => corrCost q p.1 (coneCount r₀ M p.2) ((6 * (M ^ 2 * p.2)) ^ 2)
  have key : PolyBound s fun p => Cg * (T₁ p + blockCount r₀ M p.2 + 1) ^ Kg + T₁ p + 1 := by
    have a₁ : PolyBound s fun p => p.1 := .of_le fun p => Nat.le_add_right _ _
    have a₂ : PolyBound s fun p => p.2 := .of_le fun p => Nat.le_add_left _ _
    have b₁ : PolyBound s fun p => coneCount r₀ M p.2 :=
      (PolyBound.const _).mul ((PolyBound.const (576 * r₀ * M ^ 5)).mul a₂)
    have b₂ : PolyBound s fun p => blockCount r₀ M p.2 :=
      (PolyBound.const _).mul (((PolyBound.const (M ^ 2)).mul a₂).pow 2)
    have b₃ : PolyBound s T₁ := ((((((PolyBound.const 2).mul b₁).add (.const 3)).mul (a₁.add (.const 1))).add
      (.const (synthDepth q 1))).add (((PolyBound.const 6).mul ((PolyBound.const (M ^ 2)).mul a₂)).pow 2)).add
        (.const 1)
    exact (((PolyBound.const Cg).mul (((b₃.add b₂).add (.const 1)).pow Kg)).add b₃).add (.const 1)
  obtain ⟨C, K, key⟩ := key
  refine ⟨Cs + 1 + 8 / c * (3 * κ₁ + 2 + (2 * κ₀ + 2) * C₁),
    3 * κ₁ + 2 * κ₀ + 5 + (2 * κ₀ + 2) * (1 + C₁), C, K, ?_, by positivity, ?_⟩
  · have : 0 ≤ 8 / c * (3 * κ₁ + 2 + (2 * κ₀ + 2) * C₁) := by positivity
    linarith
  intro L _ b H G hM hs j T δ hj hδ hin g hg
  have hb := strength_nonneg H
  have hC' : 0 ≤ 8 / c * (3 * κ₁ + 2 + (2 * κ₀ + 2) * C₁) := by positivity
  have hj' : j + 1 ≤ G.p := Nat.succ_le_of_lt hj
  subst hM
  set r := G.len j with hr
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast G.len_pos j
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast G.len_pos j
  have hlog := hs.trans (Real.log_le_log (by exact_mod_cast G.s_pos)
    (by exact_mod_cast G.s_le_len j : (G.s : ℝ) ≤ r))
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr₁
  -- the gates of `lengthLayers` are the adjoints of the grouped corrections
  rw [Scales.lengthLayers, dif_pos hj'] at hg
  obtain ⟨g', hg', rfl⟩ := mem_adjLayers.mp hg
  refine BlockGate.adj ?_
  have hsz : g'.size ≤ 1 := by
    refine (hsize H G rfl ((mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hs) hj' rapid_F g'
      hg').trans ?_
    refine Real.exp_le_one_iff.mpr ?_
    have := tailRate_pos r₀
    have h₁ : 0 ≤ (G.len j : ℝ) * Real.log (G.len j) := mul_nonneg hr₀.le hlogr
    nlinarith
  obtain ⟨k, -, -, rfl⟩ := mem_blockLayers hg'
  have hcost := key (T, r)
  set n₀ := coneCount r₀ G.M r with hn₀
  set n₁ := blockCount r₀ G.M r with hn₁
  set α := Real.exp (C₁ * (1 + b)) with hα
  set a := Real.exp (-(c * (r * Real.log r))) with ha
  obtain ⟨c₀, c₁⟩ := counts_eq r₀ G.M r
  rw [← hκ₀] at c₀
  rw [← hκ₁] at c₁
  have hα₁ : 1 ≤ α := Real.one_le_exp (by positivity)
  have ha₀ : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ c * (r * Real.log r) := by positivity
    linarith)
  have hn : ((2 * n₀ + 2 : ℕ) : ℝ) = 2 * (κ₀ * r) + 2 := by push_cast; rw [c₀]
  have hscale : 3 * (n₁ : ℝ) * (α ^ (2 * n₀ + 2) * a) ≤ Real.exp (-(c / 2 * (r * Real.log r))) := by
    rw [c₁]
    refine scale_small hC₁ hc k₀ k₁ (by linarith) hb hr₀ hlog ?_ hn
    have : c / 8 * (Cs + 1 + 8 / c * (3 * κ₁ + 2 + (2 * κ₀ + 2) * C₁)) =
        c / 8 * (Cs + 1) + (3 * κ₁ + 2 + (2 * κ₀ + 2) * C₁) := by field_simp
    rw [this]
    have : 0 ≤ c / 8 * (Cs + 1) := by positivity
    linarith
  have herr : 3 * (n₁ : ℝ) * ((2 * n₀ + 3) * δ * (2 * α) ^ (2 * n₀ + 2)) ≤
      δ * Real.exp ((3 * κ₁ + 2 * κ₀ + 5 + (2 * κ₀ + 2) * (1 + C₁)) * (1 + b) * r) := by
    rw [c₀, c₁]
    exact error_small hC₁ k₀ k₁ hb hr₁ hδ hn
  have hexp : Real.exp (-(c / 2 * (r * Real.log r))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ c / 2 * (r * Real.log r) := by positivity
    linarith)
  have hT₁ : (6 * (G.M ^ 2 * r)) ^ 2 + synthDepth q 1 ≤ T₁ (T, r) := by
    change _ ≤ corrCost q T (coneCount r₀ G.M r) ((6 * (G.M ^ 2 * r)) ^ 2)
    rw [corrCost]; omega
  have hzone : #(G.zone (j + 1) k.2) ≤ T₁ (T, r) :=
    (card_zone_le G hj' k.2).trans ((Nat.le_add_right _ _).trans hT₁)
  have hn₁' : 1 ≤ n₁ := Nat.mul_pos (one_le_setsAt r₀)
    (pow_pos (Nat.mul_pos (pow_pos G.M_pos 2) (G.len_pos j)) 2)
  by_cases hcase : δ ≤ 1 ∧ (n₁ : ℝ) * ((2 * n₀ + 3) * δ * (2 * α) ^ (2 * n₀ + 2)) ≤ 1 / 2
  · -- the calculus for groups
    have h₁ : ∀ g ∈ ((G.late j).filter fun Z => decide (G.block (j + 1) Z = k)).map (G.corr H rapid_F j),
        BlockGate (T₁ (T, r)) ((2 * n₀ + 3) * δ * (2 * α) ^ (2 * n₀ + 2)) (α ^ (2 * n₀ + 2) * a)
          g := fun g hg => by
      obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg
      have hZ' := (List.mem_filter.mp hZ).1
      exact blockGate_corr hq hj' hZ' hα₁ hδ hcase.1 ha₀ ha₁ (fun Y hY h₀ => (hin Y hY h₀).1)
        (fun h₀ => (hin Z hZ' h₀).2.1) fun h₀ => (hin Z hZ' h₀).2.2
    have h₂ := hgroup (S := G.zone (j + 1) k.2) (fun g' hg' => by
        obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hg'
        obtain ⟨h₃, h₄⟩ := List.mem_filter.mp hZ
        rw [← of_decide_eq_true h₄]
        exact G.corr_supp_subset H rapid_F hj' h₃) h₁ hzone
      (by rw [List.length_map]; exact length_block_le G hj' k) hn₁' (by positivity) (by positivity)
      (by rw [mul_add]; linarith)
    refine ((h₂.mono_scale hq hscale).mono (le_trans ?_ hcost) herr)
    change _ ≤ Cg * (T₁ (T, r) + n₁ + 1) ^ Kg + T₁ (T, r) + 1
    omega
  · -- the error is larger than the gate
    refine BlockGate.of_size_le_error hq ((hzone.trans ?_).trans hcost) ((?_ : _ ≤ _).trans hcost)
      (Real.exp_pos _) (hsz.trans ?_)
    · change _ ≤ Cg * (T₁ (T, r) + n₁ + 1) ^ Kg + T₁ (T, r) + 1
      omega
    · change _ ≤ Cg * (T₁ (T, r) + n₁ + 1) ^ Kg + T₁ (T, r) + 1
      omega
    · rcases not_and_or.mp hcase with h₁ | h₁
      · have h₂ : 1 ≤ Real.exp ((3 * κ₁ + 2 * κ₀ + 5 + (2 * κ₀ + 2) * (1 + C₁)) * (1 + b) * r) :=
          Real.one_le_exp (by positivity)
        nlinarith [not_le.mp h₁]
      · linarith [not_le.mp h₁]

/-! ### The gates of the framed list -/

open GateBlocks in
/-- **Blocks for all gates of the framed list**, the hypothesis on the gates in `KernelPhase.lean`. The list
consists of the thermal corrections with lengths between `ℓ` and `X₀` and of the layers `Gs` at the base
length `ℓ`. The inputs are blocks for the steps and for the relative changes at the stages `j` with
`ℓ < G.len j ≤ X₀`. A gate of a layer of length `r` has blocks at the scale `e^{-c' r log r}` with
`c' = min (c / 2) c₁`. The cost is polynomial in `X₀` and in the cost `T` of the inputs, times the depth of
exact synthesis for the gates of the base length, which is `e^{O((K ℓ)²)}`. The error is
`δ e^{C₂ (1 + b) X₀}`. -/
theorem exists_blockGate_framed (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ M K M' : ℕ) {C₁ c : ℝ} (hC₁ : 0 ≤ C₁)
    (hc : 0 < c) : ∃ (C₀ C₂ : ℝ) (C N : ℕ), 1 ≤ C₀ ∧ 0 ≤ C₂ ∧
    ∀ {L : ℕ} [NeZero L] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {ℓ X₀ T : ℕ} {δ c₁ : ℝ} {Gs : List (List (Gate (Site L) q))}, 1 ≤ ℓ →
      ℓ ≤ X₀ → 0 ≤ δ →
      PreparationList Site.dist K M' ℓ c₁ (correctionList G H ℓ X₀ ++ Gs.map fun m => (ℓ, m)) →
      (∀ j < G.p, ℓ < G.len j → G.len j ≤ X₀ → ∀ Z ∈ G.late j, H.term Z ≠ 0 →
        StepBlocks G H j Z T δ (Real.exp (C₁ * (1 + b))) ∧
        StepBlocks G H (j + 1) Z T δ (Real.exp (C₁ * (1 + b))) ∧
        DiffBlocks G H j Z T δ (Real.exp (-(c * (G.len j * Real.log (G.len j)))))) →
      ∀ p ∈ framedLayers ℓ (correctionList G H ℓ X₀ ++ Gs.map fun m => (ℓ, m)), ∀ g ∈ p.2,
        BlockGate (C * (X₀ + T + 1) ^ N * synthDepth q ((2 * (K * ℓ) + 1) ^ 2 + 1))
          (δ * Real.exp (C₂ * (1 + b) * X₀)) (Real.exp (-(min (c / 2) c₁ * (p.1 * Real.log p.1)))) g := by
  obtain ⟨C₀, C₂, C', N', hC₀, hC₂, h₁⟩ := exists_blockGate_lengthLayers q hq r₀ M hC₁ hc
  -- the cost
  have key : PolyBound (fun p : ℕ × ℕ => p.1 + p.2) fun p => C' * (p.2 + p.1 + 1) ^ N' + 2 +
      2 * ((M' + 1) * (2 * (K * p.1 + 2 * (K * M' * p.1)) + 1) ^ 2) := by
    have a₁ : PolyBound (fun p : ℕ × ℕ => p.1 + p.2) fun p => p.1 := .of_le fun p => Nat.le_add_right _ _
    have a₂ : PolyBound (fun p : ℕ × ℕ => p.1 + p.2) fun p => p.2 := .of_le fun p => Nat.le_add_left _ _
    exact (((PolyBound.const C').mul (((a₂.add a₁).add (.const 1)).pow N')).add (.const 2)).add
      ((PolyBound.const 2).mul ((PolyBound.const (M' + 1)).mul ((((PolyBound.const 2).mul
        (((PolyBound.const K).mul a₁).add ((PolyBound.const 2).mul ((PolyBound.const (K * M')).mul a₁)))).add
          (.const 1)).pow 2)))
  obtain ⟨C, N, key⟩ := key
  refine ⟨C₀, C₂, C, N, hC₀, hC₂, ?_⟩
  intro L _ b H G hM hs ℓ X₀ T δ c₁ Gs hℓ hℓX hδ hLs hin p hp g hg
  have hb := strength_nonneg H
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
  obtain ⟨hlen, h₂⟩ : p₀.1 ≤ X₀ ∧ BlockGate ((C' * (T + X₀ + 1) ^ N' + 2) * S)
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
      refine ⟨h₄, (h₆.mono_scale hq (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog)))).mono ?_ ?_⟩
      · calc C' * (T + p₀.1 + 1) ^ N' + 1 ≤ C' * (T + X₀ + 1) ^ N' + 2 :=
              Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by norm_num)
          _ ≤ _ := Nat.le_mul_of_pos_right _ hS₁
      · exact mul_le_mul_of_nonneg_left (hexp (Nat.cast_nonneg _) (Nat.cast_le.mpr h₄)) hδ
    · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hp₀
      have h₃ : g₀.size ≤ Real.exp (-(c₁ * (ℓ * Real.log ℓ))) :=
        (hLs.gates _ (List.mem_append_right _ hp₀) g₀ (hm.subset hg₀)).resolve_left (hweak g₀ hg₀)
      have h₄ := BlockGate.of_size_le hq (card_le_of_diamLE hdiam) (Real.exp_pos _) h₃
      refine ⟨hℓX, (h₄.mono_scale hq (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog)))).mono ?_ (by positivity)⟩
      calc S + 1 ≤ 2 * S := by omega
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  -- the conjugation by the frame
  have h₃ := h₂.framed hLs hs₂ hℓ (hdiam.mono (Nat.mul_le_mul_left K hlen))
  rw [e₁]
  refine h₃.mono ?_ le_rfl
  have h₄ : synthDepth q ((2 * (K * ℓ) + 1) ^ 2) ≤ S := synthDepth_mono (Nat.le_succ _)
  have h₅ : (2 * (K * X₀ + 2 * (K * M' * ℓ)) + 1) ^ 2 ≤ (2 * (K * X₀ + 2 * (K * M' * X₀)) + 1) ^ 2 := by
    gcongr
  calc _ ≤ (C' * (T + X₀ + 1) ^ N' + 2) * S +
        2 * ((M' + 1) * (2 * (K * X₀ + 2 * (K * M' * X₀)) + 1) ^ 2 * S) := by gcongr
    _ = (C' * (T + X₀ + 1) ^ N' + 2 +
          2 * ((M' + 1) * (2 * (K * X₀ + 2 * (K * M' * X₀)) + 1) ^ 2)) * S := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (key (X₀, T))

/-- **Blocks for the gates of a branch of the Gibbs state**, in the notation of `exists_gibbs_circuit`. The
constants `K`, `k`, `c₁` are those of the resolution at the base length, and `C'`, `c'` are those of
Proposition 5. The conclusion holds for every gate `g` of
`framedGates ℓ (correctionList G H ℓ X₀ ++ Gs.map fun m => (ℓ, m))`, where `p.1` is the length of its
layer. -/
theorem exists_blockGate_branch (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r₀ M K k : ℕ) {C₁ c : ℝ} (hC₁ : 0 ≤ C₁)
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
        BlockGate (C * (X₀ + T + 1) ^ N * synthDepth q ((2 * (K * ℓ) + 1) ^ 2 + 1))
          (δ * Real.exp (C₂ * (1 + b) * X₀)) (Real.exp (-(min (c / 2) c₁ * (p.1 * Real.log p.1)))) g := by
  obtain ⟨C₀, C₂, C, N, hC₀, hC₂, h⟩ := exists_blockGate_framed q hq r₀ M K (2 * 256 + k) hC₁ hc
  refine ⟨C₀, C₂, C, N, hC₀, hC₂, ?_⟩
  intro L _ b H G hM hs C' c' c₁ hF hCK hcc ℓ X₀ T δ Gs hℓ hℓX hδ hGs hin
  exact h H G hM hs hℓ hℓX hδ ((hF.preparationList hCK hcc).append_branch hGs) hin

/-! ### The inputs by exact synthesis -/

open GateBlocks in
/-- **The inputs (S) and (D) by exact synthesis.** They hold without error at the scales of
`exists_blockGate_lengthLayers`, with a cost that is exponential in `r ^ 2` for `r = G.len j`. This shows that
the hypotheses can be satisfied together. The polynomial cost has to come from registers for the time
integrals. -/
theorem exists_inputs_of_synthesis (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {L q : ℕ} [NeZero L] [NeZero q] {b : ℝ} (H : Interaction L q r₀ b) (G : Scales L r₀), 2 ≤ q → G.M = M →
      C₀ * (1 + b) ≤ Real.log G.s → ∀ {j : ℕ}, j < G.p → ∀ Z ∈ G.late j,
        StepBlocks G H j Z (synthDepth q ((6 * (M ^ 2 * G.len j)) ^ 2 + 1)) 0
          (Real.exp (flowConst * (1 + b))) ∧
        StepBlocks G H (j + 1) Z (synthDepth q ((6 * (M ^ 2 * G.len j)) ^ 2 + 1)) 0
          (Real.exp (flowConst * (1 + b))) ∧
        DiffBlocks G H j Z (synthDepth q ((6 * (M ^ 2 * G.len j)) ^ 2 + 1)) 0
          (Real.exp (-(tailRate r₀ / 2 * (G.len j * Real.log (G.len j))))) := by
  have hκ := flowConst_nonneg
  have hρ := tailRate_pos r₀
  refine ⟨tailThreshold r₀ + 2 / tailRate r₀ * (14 * flowConst), ?_, ?_⟩
  · have := one_le_tailThreshold r₀
    have : 0 ≤ 2 / tailRate r₀ * (14 * flowConst) := by positivity
    linarith
  intro L q _ _ b H G hq hM hs j hj Z hZ
  subst hM
  have hb := strength_nonneg H
  have hj' : j + 1 ≤ G.p := Nat.succ_le_of_lt hj
  have h0 : 0 ≤ 2 / tailRate r₀ * (14 * flowConst) := by positivity
  have hT1 := one_le_tailThreshold r₀
  have hlog := hs.trans (Real.log_le_log (by exact_mod_cast G.s_pos)
    (by exact_mod_cast G.s_le_len j : (G.s : ℝ) ≤ G.len j))
  have hlog₁ : tailThreshold r₀ * (1 + b) ≤ Real.log (G.len j) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hlog
  have hr₀ : (0 : ℝ) < G.len j := by exact_mod_cast G.len_pos j
  have hr₁ : (1 : ℝ) ≤ G.len j := by exact_mod_cast G.len_pos j
  have hterm : ‖H.term Z‖ ≤ b :=
    norm_term_le H (G.nonempty_of_lev_pos (G.mem_order.mp (G.mem_late.mp hZ).1).1)
  -- the regions
  have hsub : G.region j Z ∪ G.region (j + 1) Z ⊆ G.zone (j + 1) (G.idx (j + 1) (anchor Z)) :=
    (subset_thicken _ _).trans (G.thicken_region_subset hj' (G.mem_late.mp hZ).2)
  have hcard : ∀ {S : Finset (Site L)}, S ⊆ G.region j Z ∪ G.region (j + 1) Z →
      synthDepth q (#S + 1) ≤ synthDepth q ((6 * (G.M ^ 2 * G.len j)) ^ 2 + 1) := fun h =>
    synthDepth_mono (Nat.succ_le_succ ((card_le_card (h.trans hsub)).trans (card_zone_le G hj' _)))
  -- the steps
  have step : ∀ i, G.region i Z ⊆ G.region j Z ∪ G.region (j + 1) Z → StepBlocks G H i Z
      (synthDepth q ((6 * (G.M ^ 2 * G.len j)) ^ 2 + 1)) 0 (Real.exp (flowConst * (1 + b))) := fun i hi => by
    obtain ⟨h₁, h₂⟩ := G.stepGate_costLE H rapid_F i Z
    have h₃ : Real.exp (flowConst * ‖H.term Z‖) ≤ Real.exp (flowConst * (1 + b)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hκ)
    exact ⟨(NearBlock.of_norm_le hq _ (Real.exp_pos _) (h₁.trans h₃)).mono (hcard hi) le_rfl,
      (NearBlock.of_norm_le hq _ (Real.exp_pos _) (h₂.trans h₃)).mono (hcard hi) le_rfl⟩
  refine ⟨step j subset_union_left, step (j + 1) subset_union_right,
    (NearBlock.of_norm_le hq _ (Real.exp_pos _) ?_).mono (hcard Subset.rfl) le_rfl⟩
  -- the relative change
  set X := (G.len j : ℝ) * Real.log (G.len j) with hX
  have hE := G.evoBounds_op H hlog₁ (le_refl √(G.len j : ℝ))
  have htail : (1 : ℝ) * Real.exp (-(1 / 5) * Real.exp √(G.len j : ℝ)) ≤ Real.exp (-tailRate r₀ * X) := by
    rw [one_mul]; exact kernel_tail_le r₀ hr₁
  have hX₀ : 0 ≤ X := mul_nonneg hr₀.le (Real.log_nonneg hr₁)
  have hδ₁ : Real.exp (-tailRate r₀ * X) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  obtain ⟨h₁, -⟩ := ratio_sub_one_le (MatNorm.op _) (G.continuous_gen H rapid_F (j + 1) Z)
    (G.continuous_gen H rapid_F j Z) (M := flowConst * 2 * b)
    (δ := flowConst * (3 * Real.exp (-tailRate r₀ * X)) * b)
    (fun w hw => (hE.gen_le rapid_F (Real.sqrt_nonneg _) zero_le_one zero_le_one hZ hw).trans (by
      gcongr; linarith)) (by positivity)
    (fun w hw => (hE.gen_sub_le rapid_F (Real.sqrt_nonneg _) (Real.exp_pos _).le zero_le_one hZ hw).trans (by
      gcongr; linarith))
  obtain ⟨-, k₁, -⟩ := le_mul_log (ε := tailRate r₀ / 2) (K := 14 * flowConst)
    (by linarith : 1 ≤ tailThreshold r₀ + 2 / tailRate r₀ * (14 * flowConst)) hb hr₀ hlog (by positivity) (by
      have e : tailRate r₀ / 2 * (tailThreshold r₀ + 2 / tailRate r₀ * (14 * flowConst)) =
          tailRate r₀ / 2 * tailThreshold r₀ + 14 * flowConst := by field_simp
      rw [e]
      have : 0 ≤ tailRate r₀ / 2 * tailThreshold r₀ := by positivity
      linarith)
  rw [← hX] at k₁
  -- the exponent
  have h₂ : 2 * (Real.exp (4 * (flowConst * 2 * b)) * (flowConst * (3 * Real.exp (-tailRate r₀ * X)) * b)) ≤
      Real.exp (-(tailRate r₀ / 2 * X)) := by
    have h₃ : 6 * flowConst * b ≤ Real.exp (6 * flowConst * b) := by
      linarith [Real.add_one_le_exp (6 * flowConst * b)]
    calc _ = 6 * flowConst * b * Real.exp (4 * (flowConst * 2 * b)) * Real.exp (-tailRate r₀ * X) := by ring
      _ ≤ Real.exp (6 * flowConst * b) * Real.exp (4 * (flowConst * 2 * b)) *
            Real.exp (-tailRate r₀ * X) := by gcongr
      _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith
  have h₄ : Real.exp (-(tailRate r₀ / 2 * X)) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ tailRate r₀ / 2 * X := by positivity
    linarith)
  exact h₁.trans ((GateCalculus.exp_sub_one_le_two_mul (by positivity) (by linarith)).trans h₂)

end GibbsDepth
