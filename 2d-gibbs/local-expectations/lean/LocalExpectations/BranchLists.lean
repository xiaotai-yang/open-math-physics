import LocalExpectations.LabelInfluence
import LocalExpectations.LocalFilter
import LocalExpectations.RoundingLayers

/-!
# The branches of the measurement as lists of gates

This file connects the Gibbs state with the label patterns of Section 4.3 and with Lemma 4.

**The list.** For a label pattern the vector of the branch is `√ρ U† N`, where `U = frame G H` is the frame of
the exact interaction `H` and `N` are the operations of the pattern on the copy. The two passes and the
pattern belong to a rounded interaction `H'`, because the programs look them up in a finite table.
`branchOps G H H' Bs` is the list of all gates: 1. the thermal corrections of `H` for all lengths
(`G.lengthLayers`, Proposition 5 of the depth paper), 2. the rounding layers of `H` and `H'` at the cell size
`s` (`roundingLayers`), 3. the physical layers of `H'` (`G.physLayers`, Lemma 13 of the depth paper), 4. the
layers `Bs` of the pattern (`Pattern.exists_layers`).

**The results.**
* `root_mul_frame_rounded`: the amplitude `e^(-K/2) U†` is the product of the corrections 1 to 3 times the
  oriented amplitude of `H'`. The physical layers are those of `H'`, so no bound for the change of the tilted
  gates is needed.
* `asVector_branchMatrix`: the vector of a branch is prepared by `branchOps`.
* `exists_branchCorrections`: the corrections satisfy the hypotheses of Lemma 4 if the rounding is fine
  enough.
* `exists_branch_decay_ops`: Lemma 4 for every ordered part of the list.
* `exists_branch_clusters`: the decay of correlations in the branches, in the form `Clusters` that the labels
  need, with explicit conditions on the parameters.
* `decays_branch`: the same for the states `σ_z` on the sites, in the form `Decays` of Proposition 1.
* `Clusters.withLetters`: further registers with fixed letters do not matter.
* `exists_parameters`: all conditions on the parameters can be satisfied, together with those of Lemma 3.
-/

noncomputable section
open Matrix Finset GibbsDepth GibbsDepth.Assembly GibbsDepth.Restoration
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LocalExpectations

/-! ### The corrections of a branch -/

section Corrections
variable {L r₀ q : ℕ} [NeZero L] [NeZero q] (G : Scales L r₀) {b b' : ℝ}

/-- **The corrections of a branch** with their lengths, the last one first: the thermal corrections of the
exact interaction `H`, and at the cell size `s` the rounding layers and the physical layers of the rounded
interaction. -/
def branchCorrections (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    List (ℕ × List (Gate (Site L) q)) :=
  stageList G.len (G.lengthLayers H) G.p ++ (roundingLayers G H H' ++ G.physLayers H' 0).map fun l => (G.s, l)

/-- **The list of a branch**: the corrections and then the layers `Bs` of a label pattern. -/
def branchOps (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b')
    (Bs : List (List (Gate (Spins L) q))) : List (Gate (Spins L) q) :=
  branchGates (liftCorrections (branchCorrections G H H')) Bs

omit [NeZero q] in
/-- The amplitude `e^(-K/2) U†` and the base amplitude. -/
theorem root_mul_frame_base (H : Interaction L q r₀ b) : GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
    G.transfer H G.p * ((G.Vamp H 0)ᴴ * G.cellRoot H * G.Uamp H 0) := by
  have h₂ := congrArg conjTranspose (G.exact_relation H)
  rw [conjTranspose_mul, conjTranspose_mul, G.cellRoot_isHermitian,
    gibbsRoot_isHermitian (energy_isHermitian H)] at h₂
  rw [frame, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, h₂,
    G.conjTranspose_Vamp H le_rfl]
  simp only [Matrix.mul_assoc]

theorem gprod_branchCorrections (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') :
    gprod ((branchCorrections G H H').map Prod.snd).flatten =
      G.transfer H G.p * (gprod (roundingLayers G H H').flatten * gprod (G.physLayers H' 0).flatten) := by
  rw [branchCorrections, flatten_append_branch, gprod_append, gprod_stageList, List.flatten_append,
    gprod_append]
  rfl

end Corrections

/-- **The amplitude of a branch with rounded data.** The square root of the Gibbs operator of the exact
interaction `H`, turned by its frame, is a product of small corrections times the oriented amplitude of the
interaction `H'`. The corrections are given by `branchCorrections`. There is no condition on `H`. -/
theorem root_mul_frame_rounded (r₀ M : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {L q : ℕ} [NeZero L] [NeZero q] {b b' : ℝ}
    (H : Interaction L q r₀ b) (H' : Interaction L q r₀ b') (G : Scales L r₀), G.M = M →
      C₀ * (1 + b') ≤ Real.log G.s →
      GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
        gprod ((branchCorrections G H H').map Prod.snd).flatten * G.tiltAmp H' := by
  obtain ⟨C₀, C, c, hC₀, -, h⟩ := oriented_base r₀ M
  refine ⟨C₀, hC₀, fun {L q} _ _ {b b'} H H' G hM hs => ?_⟩
  obtain ⟨-, -, h₁, -⟩ := h H' G hM hs
  rw [root_mul_frame_base, ← gprod_roundingLayers G H H', h₁, gprod_branchCorrections]
  simp only [Matrix.mul_assoc]

/-- The number of the layers at the cell size, and twice the number of layers of one stage. -/
def correctionCount : ℕ := 2 * 256 + (385 * 16 + 256)

/-- **The corrections are small.** The constants `K`, `C₀`, `c` depend only on the range and on `M`. For every
cell size `s` and every bound `b` there is a precision `ε₀`: if the terms of `H` and `H'` differ by at most
`ε₀`, then the corrections form a list as in Lemma 4, and all of them are close to the identity. -/
theorem exists_branchCorrections (r₀ M : ℕ) : ∃ (K : ℕ) (C₀ c : ℝ), 1 ≤ C₀ ∧ 0 < c ∧ ∀ (s : ℕ) (b : ℝ),
    C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ}
      (H : Interaction L q r₀ b₁) (H' : Interaction L q r₀ b₂) (G : Scales L r₀), b₁ ≤ b → b₂ ≤ b → G.M = M →
      G.s = s → (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
        PreparationList Site.dist K correctionCount s c (branchCorrections G H H') ∧
        ∀ p ∈ branchCorrections G H H', ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1))) := by
  obtain ⟨C₁, K₁, c₁, hC₁, hc₁, h₁⟩ := thermal_list_of_scales r₀ M
  obtain ⟨C₂, K₂, c₂, hC₂, hc₂, h₂⟩ := oriented_base r₀ M
  refine ⟨K₁ + K₂ + roundingDiam M, max C₁ C₂, min c₁ c₂, hC₁.trans (le_max_left _ _), lt_min hc₁ hc₂,
    fun s b hs => ?_⟩
  set c := min c₁ c₂ with hc
  set A := RoundingLayers.roundingConst M s b with hA
  set t := Real.log (1 + Real.exp (-(c * (s * Real.log s)))) with ht
  have ht0 : 0 < t := Real.log_pos (by linarith [Real.exp_pos (-(c * (s * Real.log s)))])
  set N : ℝ := 2 ^ (2 * r₀ + 1) ^ 2 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨min 1 (t / (|A| + 1)) / N, div_pos (lt_min one_pos (div_pos ht0 (by positivity))) hN0, ?_⟩
  intro L q _ _ b₁ b₂ H H' G hb₁ hb₂ hM hGs hd
  have hb₁0 := strength_nonneg H
  have hb₂0 := strength_nonneg H'
  have hb : 0 ≤ b := hb₁0.trans hb₁
  have hs₁ : C₁ * (1 + b₁) ≤ Real.log G.s := by
    rw [hGs]
    exact (mul_le_mul (le_max_left _ _) (by linarith) (by linarith)
      (by linarith [le_max_left C₁ C₂])).trans hs
  have hs₂ : C₂ * (1 + b₂) ≤ Real.log G.s := by
    rw [hGs]
    exact (mul_le_mul (le_max_right _ _) (by linarith) (by linarith)
      (by linarith [le_max_right C₁ C₂])).trans hs
  obtain ⟨-, h₃, -⟩ := h₁ H G hM hs₁
  obtain ⟨-, ⟨h₄, h₅⟩, -, -⟩ := h₂ H' G hM hs₂
  have hlen : ∀ j, 0 ≤ (G.len j : ℝ) * Real.log (G.len j) := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast G.len_pos j))
  have hs0 : 0 ≤ (G.s : ℝ) * Real.log G.s := by have := hlen 0; rwa [G.len_zero] at this
  -- the sizes of the three kinds of gates
  have hw₁ : ∀ j < G.p, ∀ g ∈ (G.lengthLayers H j).flatten,
      g.size ≤ Real.exp (-(c * (G.len j * Real.log (G.len j)))) := fun j hj g hg => by
    refine ((h₃ j hj).2.1 g hg).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (hlen j)
    rw [hc]; linarith
  have hw₂ : ∀ g ∈ (G.physLayers H' 0).flatten, g.size ≤ Real.exp (-(c * (G.s * Real.log G.s))) :=
    fun g hg => by
    refine (h₅ g hg).trans (Real.exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hs0
    rw [hc]; linarith
  have hclose : Close H H' (min 1 (t / (|A| + 1))) := by
    have h := Close.of_terms hd
    rwa [← hN, mul_div_cancel₀ _ hN0.ne'] at h
  have hw₃ : ∀ g ∈ (roundingLayers G H H').flatten, g.size ≤ Real.exp (-(c * (G.s * Real.log G.s))) :=
    fun g hg => by
    refine (RoundingLayers.size_roundingLayers G hb₁ hb₂ hclose (min_le_left _ _) g hg).trans ?_
    have h₆ : RoundingLayers.roundingConst G.M G.s b * min 1 (t / (|A| + 1)) ≤ t := by
      rw [hM, hGs, ← hA]
      calc A * min 1 (t / (|A| + 1)) ≤ |A| * (t / (|A| + 1)) :=
            mul_le_mul (le_abs_self A) (min_le_right _ _) (le_min zero_le_one (by positivity)) (abs_nonneg A)
        _ ≤ (|A| + 1) * (t / (|A| + 1)) := by gcongr; linarith
        _ = t := mul_div_cancel₀ _ (by positivity)
    have h₇ := Real.exp_le_exp.mpr h₆
    have h₈ : Real.exp t = 1 + Real.exp (-(c * (s * Real.log s))) := Real.exp_log (by positivity)
    rw [h₈, hGs] at h₇
    rw [hGs]
    linarith
  have hw₄ : ∀ g ∈ (roundingLayers G H H' ++ G.physLayers H' 0).flatten,
      g.size ≤ Real.exp (-(c * (G.s * Real.log G.s))) := fun g hg => by
    rw [List.flatten_append, List.mem_append] at hg
    exact hg.elim (hw₃ g) (hw₂ g)
  -- the two parts of the list
  have p₁ : PreparationList Site.dist (K₁ + K₂ + roundingDiam M) (2 * 256) G.s c
      (stageList G.len (G.lengthLayers H) G.p) :=
    preparationList_stageList (fun j _ => by
      rw [G.len_succ]; exact Nat.mul_le_mul_right _ (le_trans (by norm_num) G.hM)) (fun j _ => G.s_le_len j)
      (fun j hj => (h₃ j hj).1.mono le_rfl (Nat.mul_le_mul_right _ (by omega))) hw₁
  have p₂ : IsBranch (385 * 16 + 256) ((K₁ + K₂ + roundingDiam M) * G.s)
      (Real.exp (-(c * (G.s * Real.log G.s)))) (roundingLayers G H H' ++ G.physLayers H' 0) := by
    refine ⟨((layered_roundingLayers G H H').mono le_rfl ?_).append (h₄.mono le_rfl ?_), fun g hg =>
      Or.inr (hw₄ g hg)⟩
    · rw [hM]; exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_le_mul_right _ (by omega)
  have hP := p₁.append_branch p₂
  refine ⟨hGs ▸ hP, fun p hp g hg => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨j, hj, e, hl⟩ := mem_stageList hp
    rw [e]
    exact hw₁ j hj g (List.mem_flatten.mpr ⟨_, hl, hg⟩)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact hw₄ g (List.mem_flatten.mpr ⟨_, hl, hg⟩)

open BranchVector

namespace BranchLists

/-! ### Matrices as vectors -/

section Vectors
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The inner product of two matrices as vectors. -/
theorem star_asVector (N N' : Matrix (Word A q) (Word B q) ℂ) :
    star (asVector N) ⬝ᵥ asVector N' = trace (Nᴴ * N') := by
  rw [dotProduct, sum_words, trace, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [conjTranspose_apply]
  rfl

omit [NeZero q] in
theorem trace_gram (N : Matrix (Word A q) (Word B q) ℂ) : trace (Nᴴ * N) = (sqNorm N : ℂ) :=
  Complex.ext rfl (Complex.le_def.mp (posSemidef_conjTranspose_mul_self N).trace_nonneg).2.symm

omit [NeZero q] in
theorem sqNorm_conjTranspose (N : Matrix (Word A q) (Word B q) ℂ) : sqNorm Nᴴ = sqNorm N := by
  rw [sqNorm, sqNorm, conjTranspose_conjTranspose, trace_mul_comm]

omit [NeZero q] in
/-- Operators on the rows. -/
theorem vecMean_rows (N : Matrix (Word A q) (Word B q) ℂ) (X : Op A q) :
    vecMean (asVector N) (extendOp Function.Embedding.inl X) = expectOn N X / sqNorm N := by
  rw [vecMean, ← asVector_mul_left, star_asVector, star_asVector, trace_gram, expectOn, Matrix.mul_assoc]

omit [NeZero q] in
/-- Operators on the columns. -/
theorem vecMean_cols (N : Matrix (Word A q) (Word B q) ℂ) (X : Op B q) :
    vecMean (asVector N) (extendOp Function.Embedding.inr Xᵀ) = expectOn Nᴴ X / sqNorm N := by
  rw [vecMean, ← asVector_mul_right, star_asVector, star_asVector, trace_gram, expectOn,
    conjTranspose_conjTranspose, trace_mul_comm Nᴴ (N * X)]

/-- **From vectors to matrices**, for operators on the rows. -/
theorem clusters_rows {L : ℕ} {pos : A → Site L} {Λ : ℝ} {N : Matrix (Word A q) (Word B q) ℂ}
    (h : ∀ (X Y : Finset A) (F G : Op A q) (d : ℕ), SupportedOn X F → SupportedOn Y G → ‖F‖ ≤ 1 → ‖G‖ ≤ 1 →
      (∀ x ∈ X, ∀ y ∈ Y, d ≤ Site.dist (pos x) (pos y)) →
        ‖vecCov (asVector N) (extendOp Function.Embedding.inl F) (extendOp Function.Embedding.inl G)‖ ≤
          Λ * #X * #Y * Real.exp (-(d / Λ))) : Clusters pos Λ N := by
  intro X Y F G d hF hG hF1 hG1 hd
  by_cases h0 : N = 0
  · subst h0
    simp [expectOn, sqNorm]
  have hS : (0 : ℝ) < sqNorm N := sqNorm_pos h0
  have hS' : (sqNorm N : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h₁ := h X Y F G d hF hG hF1 hG1 hd
  rw [vecCov, ← map_mul, vecMean_rows, vecMean_rows, vecMean_rows] at h₁
  have e : expectOn N (F * G) * sqNorm N - expectOn N F * expectOn N G = (sqNorm N : ℂ) ^ 2 *
      (expectOn N (F * G) / sqNorm N - expectOn N F / sqNorm N * (expectOn N G / sqNorm N)) := by
    field_simp
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS.le, mul_comm]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

/-- **From vectors to matrices**, for operators on the columns. -/
theorem clusters_cols {L : ℕ} {pos : B → Site L} {Λ : ℝ} {N : Matrix (Word A q) (Word B q) ℂ}
    (h : ∀ (X Y : Finset B) (F G : Op B q) (d : ℕ), SupportedOn X F → SupportedOn Y G → ‖F‖ ≤ 1 → ‖G‖ ≤ 1 →
      (∀ x ∈ X, ∀ y ∈ Y, d ≤ Site.dist (pos x) (pos y)) →
        ‖vecCov (asVector N) (extendOp Function.Embedding.inr F) (extendOp Function.Embedding.inr G)‖ ≤
          Λ * #X * #Y * Real.exp (-(d / Λ))) : Clusters pos Λ Nᴴ := by
  intro X Y F G d hF hG hF1 hG1 hd
  by_cases h0 : N = 0
  · subst h0
    simp [expectOn, sqNorm]
  have hS : (0 : ℝ) < sqNorm N := sqNorm_pos h0
  have hS' : (sqNorm N : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have h₁ := h Y X Gᵀ Fᵀ d (supportedOn_transpose hG) (supportedOn_transpose hF)
    (by rw [GibbsDepth.norm_transpose]; exact hG1) (by rw [GibbsDepth.norm_transpose]; exact hF1)
    fun y hy x hx => by rw [Site.dist_comm]; exact hd x hx y hy
  rw [vecCov, ← map_mul, ← transpose_mul, vecMean_cols, vecMean_cols, vecMean_cols] at h₁
  rw [sqNorm_conjTranspose]
  have e : expectOn Nᴴ (F * G) * sqNorm N - expectOn Nᴴ F * expectOn Nᴴ G = (sqNorm N : ℂ) ^ 2 *
      (expectOn Nᴴ (F * G) / sqNorm N - expectOn Nᴴ G / sqNorm N * (expectOn Nᴴ F / sqNorm N)) := by
    field_simp
  rw [e, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS.le, mul_comm]
  refine mul_le_mul_of_nonneg_right (h₁.trans_eq (by ring)) (by positivity)

end Vectors

/-! ### Registers with fixed letters -/

section Fixed
variable {W F Ph : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [Fintype Ph] {q : ℕ}
  [NeZero q]

/-- The part of an operator at fixed letters `z`. -/
def fixedPart (z : Word F q) (A : Op (W ⊕ F) q) : Op W q := of fun u v => A (Sum.elim u z) (Sum.elim v z)

/-- A matrix on the registers `W`, with the letters `z` on the registers `F`. -/
def withLetters (z : Word F q) (Φ : Matrix (Word W q) Ph ℂ) : Matrix (Word (W ⊕ F) q) Ph ℂ :=
  of fun i x => if i ∘ Sum.inr = z then Φ (i ∘ Sum.inl) x else 0

omit [NeZero q] in
theorem expectOn_withLetters (z : Word F q) (Φ : Matrix (Word W q) Ph ℂ) (A : Op (W ⊕ F) q) :
    expectOn (withLetters z Φ) A = expectOn Φ (fixedPart z A) := by
  rw [expectOn, expectOn, trace, trace]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply, sum_words]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_eq_single z]
  · have h₁ : withLetters z Φ (Sum.elim v z) x = Φ v x := by
      rw [withLetters, of_apply, if_pos (Sum.elim_comp_inr v z), Sum.elim_comp_inl]
    rw [h₁]
    congr 1
    rw [Matrix.mul_apply, Matrix.mul_apply, sum_words]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_eq_single z]
    · rw [conjTranspose_apply, conjTranspose_apply, withLetters, of_apply, if_pos (Sum.elim_comp_inr u z),
        Sum.elim_comp_inl]
      rfl
    · intro z' _ hz
      rw [conjTranspose_apply, withLetters, of_apply, if_neg (by rwa [Sum.elim_comp_inr]), star_zero,
        zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · intro z' _ hz
    rw [withLetters, of_apply, if_neg (by rwa [Sum.elim_comp_inr]), mul_zero]
  · exact fun h => absurd (mem_univ _) h

theorem sqNorm_withLetters (z : Word F q) (Φ : Matrix (Word W q) Ph ℂ) :
    sqNorm (withLetters z Φ) = sqNorm Φ := by
  rw [sqNorm_eq_expectOn, sqNorm_eq_expectOn, expectOn_withLetters]
  congr 2
  ext u v
  rw [fixedPart, of_apply, one_apply, one_apply]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  have h' := congrArg (fun f : Word (W ⊕ F) q => f ∘ Sum.inl) h
  simpa only [Sum.elim_comp_inl] using h'

omit [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [NeZero q] in
theorem supportedOn_fixedPart (z : Word F q) {X : Finset (W ⊕ F)} {A : Op (W ⊕ F) q} (hA : SupportedOn X A) :
    SupportedOn (X.preimage Sum.inl Sum.inl_injective.injOn) (fixedPart z A) := by
  have hoff : ∀ {u v : Word W q}, AgreeOff (X.preimage Sum.inl Sum.inl_injective.injOn) u v →
      AgreeOff X (Sum.elim u z) (Sum.elim v z) := by
    rintro u v h (w | f) hx
    · exact h w fun hw => hx (mem_preimage.mp hw)
    · rfl
  have hon : ∀ {u v : Word W q}, AgreeOn (X.preimage Sum.inl Sum.inl_injective.injOn) u v →
      AgreeOn X (Sum.elim u z) (Sum.elim v z) := by
    rintro u v h (w | f) hx
    · exact h w (mem_preimage.mpr hx)
    · rfl
  refine ⟨fun u v h => hA.zero _ _ fun h' => h fun w hw => ?_, fun u v u' v' h h' h₁ h₂ =>
    hA.same _ _ _ _ (hoff h) (hoff h') (hon h₁) (hon h₂)⟩
  exact h' (Sum.inl w) fun hx => hw (mem_preimage.mpr hx)

omit [NeZero q] in
theorem norm_fixedPart_le (z : Word F q) (A : Op (W ⊕ F) q) : ‖fixedPart z A‖ ≤ ‖A‖ := by
  have hinj : Function.Injective fun u : Word W q => (Sum.elim u z : Word (W ⊕ F) q) := fun u v h => by
    have h' := congrArg (fun f : Word (W ⊕ F) q => f ∘ Sum.inl) h
    simpa only [Sum.elim_comp_inl] using h'
  exact norm_submatrix_le A hinj hinj

omit [NeZero q] in
/-- For operators on disjoint sets the letters `z` stay fixed. -/
theorem fixedPart_mul (z : Word F q) {X Y : Finset (W ⊕ F)} {A B : Op (W ⊕ F) q} (hA : SupportedOn X A)
    (hB : SupportedOn Y B) (hXY : Disjoint X Y) : fixedPart z (A * B) = fixedPart z A * fixedPart z B := by
  ext u v
  rw [fixedPart, of_apply, Matrix.mul_apply, Matrix.mul_apply, sum_words]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single z]
  · rfl
  · intro z' _ hz
    obtain ⟨f, hf⟩ : ∃ f, z' f ≠ z f := Function.ne_iff.mp hz
    by_cases hfX : (Sum.inr f : W ⊕ F) ∈ X
    · have hfY : (Sum.inr f : W ⊕ F) ∉ Y := fun h => disjoint_left.mp hXY hfX h
      rw [hB.zero _ _ fun h => hf (h (Sum.inr f) hfY), mul_zero]
    · rw [hA.zero _ _ fun h => hf (h (Sum.inr f) hfX).symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

omit [NeZero q] in
theorem norm_expectOn_le (Φ : Matrix (Word W q) Ph ℂ) (A : Op W q) : ‖expectOn Φ A‖ ≤ ‖A‖ * sqNorm Φ := by
  have h := CkgGap.norm_trace_mul_le_opNorm_mul_trNorm A (Φ * Φᴴ)
  rw [CkgGap.trNorm_of_posSemidef (posSemidef_self_mul_conjTranspose Φ), trace_mul_comm Φ, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc] at h
  exact h

end Fixed

end BranchLists

/-- **Registers with fixed letters** do not matter for the decay. -/
theorem Clusters.withLetters {W F Ph : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    [Fintype Ph]
    {q L : ℕ} [NeZero q] {pos : W ⊕ F → Site L} {Λ : ℝ} {Φ : Matrix (Word W q) Ph ℂ}
    (h : Clusters (pos ∘ Sum.inl) Λ Φ) (hΛ : 2 ≤ Λ) (z : Word F q) :
    Clusters pos Λ (BranchLists.withLetters z Φ) := by
  intro X Y A B d hA hB hA1 hB1 hd
  rw [BranchLists.expectOn_withLetters, BranchLists.expectOn_withLetters, BranchLists.expectOn_withLetters,
    BranchLists.sqNorm_withLetters]
  have hS := sqNorm_nonneg Φ
  by_cases hXY : Disjoint X Y
  · rw [BranchLists.fixedPart_mul z hA hB hXY]
    refine (h _ _ _ _ d (BranchLists.supportedOn_fixedPart z hA) (BranchLists.supportedOn_fixedPart z hB)
      ((BranchLists.norm_fixedPart_le z A).trans hA1) ((BranchLists.norm_fixedPart_le z B).trans hB1)
      fun x hx y hy => hd _ (mem_preimage.mp hx) _ (mem_preimage.mp hy)).trans ?_
    have hcard : ∀ X : Finset (W ⊕ F), (#(X.preimage Sum.inl Sum.inl_injective.injOn) : ℝ) ≤ #X := fun X =>
      Nat.cast_le.mpr (card_le_card_of_injOn Sum.inl (fun w hw => mem_preimage.mp hw) Sum.inl_injective.injOn)
    have h₁ := hcard X
    have h₂ := hcard Y
    gcongr
  · -- the sets meet, so the distance is zero
    obtain ⟨x, hx, hy⟩ := not_disjoint_iff.mp hXY
    have hd0 : d = 0 := by
      have := hd x hx x hy
      rwa [Site.dist_self, Nat.le_zero] at this
    have hX : (1 : ℝ) ≤ #X := by exact_mod_cast card_pos.mpr ⟨x, hx⟩
    have hY : (1 : ℝ) ≤ #Y := by exact_mod_cast card_pos.mpr ⟨x, hy⟩
    have n₁ := (BranchLists.norm_fixedPart_le z A).trans hA1
    have n₂ := (BranchLists.norm_fixedPart_le z B).trans hB1
    have n₃ : ‖BranchLists.fixedPart z (A * B)‖ ≤ 1 := (BranchLists.norm_fixedPart_le z _).trans
      ((norm_mul_le _ _).trans (mul_le_one₀ hA1 (norm_nonneg _) hB1))
    have e₁ : ‖expectOn Φ (BranchLists.fixedPart z A)‖ ≤ sqNorm Φ :=
      (BranchLists.norm_expectOn_le _ _).trans (mul_le_of_le_one_left hS n₁)
    have e₂ : ‖expectOn Φ (BranchLists.fixedPart z B)‖ ≤ sqNorm Φ :=
      (BranchLists.norm_expectOn_le _ _).trans (mul_le_of_le_one_left hS n₂)
    have e₃ : ‖expectOn Φ (BranchLists.fixedPart z (A * B))‖ ≤ sqNorm Φ :=
      (BranchLists.norm_expectOn_le _ _).trans (mul_le_of_le_one_left hS n₃)
    calc _ ≤ ‖expectOn Φ (BranchLists.fixedPart z (A * B))‖ * sqNorm Φ +
          ‖expectOn Φ (BranchLists.fixedPart z A)‖ * ‖expectOn Φ (BranchLists.fixedPart z B)‖ := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS]
      _ ≤ sqNorm Φ * sqNorm Φ + sqNorm Φ * sqNorm Φ :=
          add_le_add (mul_le_mul_of_nonneg_right e₃ hS) (mul_le_mul e₁ e₂ (norm_nonneg _) hS)
      _ = 2 * 1 * 1 * 1 * sqNorm Φ ^ 2 := by ring
      _ ≤ Λ * #X * #Y * Real.exp (-((d : ℕ) / Λ)) * sqNorm Φ ^ 2 := by
          rw [hd0, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero]
          gcongr

/-! ### The vector of a branch -/

section Branch
variable {L : ℕ} [NeZero L] {q : ℕ} [NeZero q] {r₀ : ℕ} {b b' : ℝ} {n : ℕ} [NeZero n] {sq : Site L → Vtx n}
  {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {c₁ c₂ ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ} {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v}
  {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}

omit [NeZero q] in
/-- **The matrix of a branch**, from words on the registers to words on the sites: `e^(-K/2) U† N`, where `U`
is the frame and `N` are the operations of a label pattern on the copy. -/
def branchMatrix (G : Scales L r₀) (H : Interaction L q r₀ b)
    (N : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ) :
    Matrix (Word (Site L) q) (Word (Reg L) q) ℂ :=
  GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ * N

/-- **The vector of a branch.** If the pattern `𝒬` belongs to the oriented amplitude of the rounded
interaction `H'`, and its vector is prepared by the layers `Bs`, then the vector of the branch is prepared by
the list `branchOps`. -/
theorem asVector_branchMatrix {G : Scales L r₀} {H : Interaction L q r₀ b} {H' : Interaction L q r₀ b'}
    (h : GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
        gprod ((branchCorrections G H H').map Prod.snd).flatten * G.tiltAmp H')
    {N : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ} (𝒬 : Pattern C ζ₁ ζ₂) (hN : 𝒬.matrix = G.tiltAmp H' * N)
    {a : ℝ} {Bs : List (List (Gate (Spins L) q))}
    (hv : 𝒬.vector = (a : ℂ) • (gprod Bs.flatten *ᵥ Pi.single 0 1)) :
    asVector (branchMatrix G H N) = (a : ℂ) • (gprod (branchOps G H H' Bs) *ᵥ Pi.single 0 1) := by
  rw [branchMatrix, h, Matrix.mul_assoc, ← hN, 𝒬.vector_gprod_mul, hv, branchOps, branchGates, gprod_append,
    flatten_liftCorrections, mulVec_smul, mulVec_mulVec]

/-- **The layers of a label pattern**: at most `k` layers of gates on all spins, with disjoint supports of
diameter at most `ρ`. Every gate is unitary or a small change of size at most `η`. This is what
`Pattern.exists_layers` gives. -/
structure PatternLayers (k ρ : ℕ) (η : ℝ) (Bs : List (List (Gate (Spins L) q))) : Prop where
  length_le : Bs.length ≤ k
  disjoint : ∀ l ∈ Bs, DisjointLayer l
  diam : ∀ l ∈ Bs, ∀ g ∈ l, ∀ x ∈ g.supp, ∀ y ∈ g.supp, Site.dist (Spins.pos x) (Spins.pos y) ≤ ρ
  gates : ∀ l ∈ Bs, ∀ g ∈ l, g.IsUnitary ∨ g.size ≤ η

/-- The list of a branch satisfies the hypotheses of Lemma 4. -/
theorem PatternLayers.branchList {k ρ K M s : ℕ} {c η : ℝ} {Bs : List (List (Gate (Spins L) q))}
    (hB : PatternLayers k ρ η Bs) {Ts : List (ℕ × List (Gate (Site L) q))}
    (hT : PreparationList Site.dist K M s c Ts)
    (hw : ∀ p ∈ Ts, ∀ g ∈ p.2, g.size ≤ Real.exp (-(c * (p.1 * Real.log p.1)))) :
    BranchList (posDist Spins.pos) K M k s ρ c η (liftCorrections Ts) Bs where
  corrections := preparationList_liftCorrections hT
  weak p hp g hg := by
    obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hg
    rw [size_extendGate]
    exact hw p hp' g hg'
  length_le := hB.length_le
  disjoint := hB.disjoint
  diam := hB.diam
  gates := hB.gates

end Branch

/-- **Lemma 4 for the branches of the measurement.** Let `k` be the number of layers of the label patterns.
There are numbers `Q`, `C₀`, `c` that depend only on the range `R` and on `k`, and for every cell size `s` and
every bound `b` there is a precision `ε₀`, such that the following holds. Let `H'` be a rounding of `H` with
this precision, and let `Bs` be the layers of a pattern, of diameter at most `ρ` and with small changes of
size at most `η`. If `η` and `e^{-c s log s}` are at most the inverse of `ξ = Q ρ⁹`, then in the vector
prepared by any ordered part of the list `branchOps G H H' Bs` the correlations decay with the length `ξ`. -/
theorem exists_branch_decay_ops (R k : ℕ) : ∃ (Q : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ} (H : Interaction L q R b₁) (H' : Interaction L q R b₂)
        (G : Scales L R), b₁ ≤ b → b₂ ≤ b → G.M = 10000 → G.s = s → (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
      (GibbsDepth.gibbsRoot H.energy * (frame G H)ᴴ =
        gprod ((branchCorrections G H H').map Prod.snd).flatten * G.tiltAmp H') ∧
      ∀ {ρ : ℕ} {η : ℝ} {Bs : List (List (Gate (Spins L) q))}, PatternLayers k ρ η Bs → 1 ≤ ρ → 0 ≤ η →
        (Q * ρ ^ 9 : ℕ) * η ≤ 1 → (Q * ρ ^ 9 : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 →
        ∀ {gs : List (Gate (Spins L) q)}, gs.Sublist (branchOps G H H' Bs) → ∀ (w : Word (Spins L) q)
          {X Y : Finset (Spins L)} {A B : Op (Spins L) q} {l : ℕ}, SupportedOn X A → SupportedOn Y B →
          (∀ x ∈ X, ∀ y ∈ Y, l ≤ Site.dist (Spins.pos x) (Spins.pos y)) →
          ‖vecCov (gprod gs *ᵥ Pi.single w 1) A B‖ ≤
            5 * #X * #Y * ‖A‖ * ‖B‖ * Real.exp (-(l / (Q * ρ ^ 9 : ℕ))) := by
  obtain ⟨K, C₁, c, hC₁, hc, h₁⟩ := exists_branchCorrections R 10000
  obtain ⟨C₂, hC₂, h₂⟩ := root_mul_frame_rounded R 10000
  obtain ⟨s₀, hs₀, h₃⟩ := exists_branch_decay_torus.{0} hc
  have hQ := BranchDecay.one_le_branchConst (K := K) (M := correctionCount) (k := k) (D := 4 * 4) (dim := 2)
  refine ⟨BranchDecay.branchConst K correctionCount k (4 * 4) 2, max (max C₁ C₂) s₀, c / 2, hQ,
    hC₁.trans ((le_max_left _ _).trans (le_max_left _ _)), half_pos hc, fun s b hs => ?_⟩
  set C₀ := max (max C₁ C₂) (s₀ : ℝ) with hC₀
  have hC₁₀ : C₁ ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂₀ : C₂ ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  by_cases hb : 0 ≤ b
  swap
  · -- there is no interaction with a negative bound
    exact ⟨1, one_pos, fun H _ _ hb₁ _ _ _ _ => absurd ((strength_nonneg H).trans hb₁) hb⟩
  have hs₁ : C₁ * (1 + b) ≤ Real.log s := (mul_le_mul_of_nonneg_right hC₁₀ (by linarith)).trans hs
  obtain ⟨ε₀, hε₀, h₄⟩ := h₁ s b hs₁
  refine ⟨ε₀, hε₀, fun {L q} _ _ {b₁ b₂} H H' G hb₁ hb₂ hM hGs hd => ⟨?_, ?_⟩⟩
  · refine h₂ H H' G hM ?_
    rw [hGs]
    have hb₂0 := strength_nonneg H'
    exact (mul_le_mul hC₂₀ (by linarith) (by linarith) (by linarith)).trans hs
  · intro ρ η Bs hB hρ hη h₅ h₆ gs hgs w X Y A B l hA hB' hl
    obtain ⟨h₇, h₈⟩ := h₄ H H' G hb₁ hb₂ hM hGs hd
    have hs₂ : s₀ ≤ s := by
      have h₉ : (s₀ : ℝ) ≤ Real.log s := by
        calc (s₀ : ℝ) ≤ C₀ := le_max_right _ _
          _ ≤ C₀ * (1 + b) := le_mul_of_one_le_right (by linarith) (by linarith)
          _ ≤ _ := hs
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, Nat.cast_zero, Real.log_zero] at h₉
        have : s₀ ≤ 0 := by exact_mod_cast h₉
        omega
      · have h₁₀ := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr h : (0 : ℝ) < s)
        have : (s₀ : ℝ) ≤ s := by linarith
        exact_mod_cast this
    exact h₃ (fun x => (Spins.card_pos x).le) hs₂ hρ hη (hB.branchList h₇ h₈) h₅ h₆ hgs w hA hB' hl

/-- **Decay of correlations in the branches**, for operators on the registers and for operators on the sites.
The numbers `Q`, `C₀`, `c` depend only on the range `R` and on the numbers `c₁`, `c₂` of colors of the two
passes. The precision `ε₀` depends also on the cell size `s` and on the bound `b`. The interaction `H'` is a
rounding of `H`, the passes `D`, `C` belong to the oriented amplitude of `H'`, and `N` are the operations of a
label pattern `𝒬`. The decay length is `Q ρ⁹`, where `ρ` bounds the diameters of the regions of the passes.
The last four conditions say that `Q ρ⁹` times the errors of the passes and of the corrections is at most one.
-/
theorem exists_branch_clusters (R c₁ c₂ : ℕ) : ∃ (Q : ℕ) (C₀ c : ℝ), 1 ≤ Q ∧ 1 ≤ C₀ ∧ 0 < c ∧
    ∀ (s : ℕ) (b : ℝ), C₀ * (1 + b) ≤ Real.log s → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {L q : ℕ} [NeZero L] [NeZero q] {b₁ b₂ : ℝ} (H : Interaction L q R b₁) (H' : Interaction L q R b₂)
        (G : Scales L R), b₁ ≤ b → b₂ ≤ b → G.M = 10000 → G.s = s → (∀ Z, ‖H.term Z - H'.term Z‖ ≤ ε₀) →
      ∀ {n : ℕ} [NeZero n] {sq : Site L → Vtx n} {δ₁ Λ₁ δ₂ Λ₂ η : ℝ} {ρ : ℕ} {D : DiskPass q sq δ₁ Λ₁ c₁ η ρ}
        {exc : Finset (Vtx n)} {ξ : ∀ v, D.Ξ v} {C : CorridorPass D δ₂ Λ₂ c₂ exc ξ} {ζ₁ ζ₂ : ℝ}
        (𝒬 : Pattern C ζ₁ ζ₂) (N : Matrix (Word (Site L) q) (Word (Reg L) q) ℂ), 𝒬.matrix = G.tiltAmp H' * N →
        (∀ v, DiamLE (D.region v) ρ) → (∀ e, DiamLE (C.region e) ρ) → 1 ≤ ρ →
        (Q * ρ ^ 9 : ℕ) * (6 * η) ≤ 1 → (Q * ρ ^ 9 : ℕ) * (ζ₁ * Real.exp Λ₁) ≤ 1 →
        (Q * ρ ^ 9 : ℕ) * (ζ₂ * Real.exp Λ₂) ≤ 1 → (Q * ρ ^ 9 : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 →
          Clusters (Prod.fst : Reg L → Site L) (Q * ρ ^ 9 : ℕ) (branchMatrix G H N)ᴴ ∧
          Clusters (id : Site L → Site L) (Q * ρ ^ 9 : ℕ) (branchMatrix G H N) := by
  obtain ⟨Q₀, C₀, c, hQ₀, hC₀, hc, h₁⟩ := exists_branch_decay_ops R (c₁ + c₂ + 6)
  refine ⟨5 * Q₀, C₀, c, by omega, hC₀, hc, fun s b hs => ?_⟩
  obtain ⟨ε₀, hε₀, h₂⟩ := h₁ s b hs
  refine ⟨ε₀, hε₀, ?_⟩
  intro L q _ _ b₁ b₂ H H' G hb₁ hb₂ hM hGs hd n _ sq δ₁ Λ₁ δ₂ Λ₂ η ρ D exc ξ C ζ₁ ζ₂ 𝒬 N hN hr₁ hr₂ hρ
    k₁ k₂ k₃ k₄
  obtain ⟨h₃, h₄⟩ := h₂ H H' G hb₁ hb₂ hM hGs hd
  set Ξ : ℕ := Q₀ * ρ ^ 9 with hΞ
  have hΞ1 : 1 ≤ Ξ := Nat.mul_pos hQ₀ (Nat.pow_pos hρ)
  have hΞ0 : (0 : ℝ) < Ξ := by exact_mod_cast hΞ1
  have e : ((5 * Q₀ * ρ ^ 9 : ℕ) : ℝ) = 5 * Ξ := by rw [hΞ]; push_cast; ring
  rw [e] at k₁ k₂ k₃ k₄ ⊢
  have key : ∀ {x : ℝ}, 5 * (Ξ : ℝ) * x ≤ 1 → x ≤ (Ξ : ℝ)⁻¹ := fun {x} hx => by
    rw [← one_div, le_div_iff₀ hΞ0]
    rcases le_total x 0 with h0 | h0
    · nlinarith
    · nlinarith
  obtain ⟨a, Bs, ha, hlen, hBs, hv⟩ := 𝒬.exists_layers hr₁ hr₂ (key k₁) (key k₂) (key k₃)
  have hB : PatternLayers (c₁ + c₂ + 6) ρ (Ξ : ℝ)⁻¹ Bs := ⟨hlen, fun l hl => (hBs l hl).1,
    fun l hl g hg => ((hBs l hl).2 g hg).1, fun l hl g hg => ((hBs l hl).2 g hg).2⟩
  have hvec := asVector_branchMatrix h₃ 𝒬 hN hv
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  -- the decay for operators of norm at most one on images of sets
  have decay : ∀ (X Y : Finset (Spins L)) (F F' : Op (Spins L) q) (d : ℕ), SupportedOn X F →
      SupportedOn Y F' →
      ‖F‖ ≤ 1 → ‖F'‖ ≤ 1 → (∀ x ∈ X, ∀ y ∈ Y, d ≤ Site.dist (Spins.pos x) (Spins.pos y)) →
      ‖vecCov (asVector (branchMatrix G H N)) F F'‖ ≤ 5 * Ξ * #X * #Y * Real.exp (-(d / (5 * Ξ))) := by
    intro X Y F F' d hF hF' hF1 hF1' hd'
    rw [hvec, vecCov_smul ha']
    refine (h₄ hB hρ (inv_nonneg.mpr hΞ0.le) (mul_inv_cancel₀ hΞ0.ne').le ?_ (List.Sublist.refl _) 0
      hF hF' hd').trans ?_
    · have := Real.exp_pos (-(c * (s * Real.log s)))
      nlinarith
    · have h₅ : (1 : ℝ) ≤ Ξ := by exact_mod_cast hΞ1
      have h₆ : (d : ℝ) / (5 * Ξ) ≤ d / Ξ := by
        gcongr
        linarith
      calc 5 * (#X : ℝ) * #Y * ‖F‖ * ‖F'‖ * Real.exp (-(d / (Ξ : ℕ)))
          ≤ 5 * (#X : ℝ) * #Y * 1 * 1 * Real.exp (-(d / (5 * Ξ))) := by gcongr
        _ = 5 * 1 * #X * #Y * Real.exp (-(d / (5 * Ξ))) := by ring
        _ ≤ _ := by gcongr
  constructor
  · refine BranchLists.clusters_cols fun X Y F F' d hF hF' hF1 hF1' hd' => ?_
    have h₅ := decay (X.map Function.Embedding.inr) (Y.map Function.Embedding.inr) _ _ d
      (supportedOn_extendOp Function.Embedding.inr hF) (supportedOn_extendOp Function.Embedding.inr hF')
      ((norm_extendOp _ F).le.trans hF1) ((norm_extendOp _ F').le.trans hF1') (by
        intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        exact hd' x' hx' y' hy')
    rwa [card_map, card_map] at h₅
  · refine BranchLists.clusters_rows fun X Y F F' d hF hF' hF1 hF1' hd' => ?_
    have h₅ := decay (X.map Function.Embedding.inl) (Y.map Function.Embedding.inl) _ _ d
      (supportedOn_extendOp Function.Embedding.inl hF) (supportedOn_extendOp Function.Embedding.inl hF')
      ((norm_extendOp _ F).le.trans hF1) ((norm_extendOp _ F').le.trans hF1') (by
        intro x hx y hy
        obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
        obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
        exact hd' x' hx' y' hy')
    rwa [card_map, card_map] at h₅

/-! ### The states of the branches -/

/-- The normalized square root of the Gibbs state is a positive multiple of `e^(-K/2)`. -/
theorem exists_gibbsRoot_eq {V : Type*} [Fintype V] [DecidableEq V] (K : Op V 2) (hK : K.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ gibbsRoot (gibbsEnergy K hK) = (t : ℂ) • GibbsDepth.gibbsRoot K := by
  set D := gibbsEnergy K hK with hD
  have hZ : (0 : ℝ) < √D.Z := Real.sqrt_pos.mpr D.Z_pos
  have hm : D.mat = K := Gibbs.Energy.ofHermitian_mat K hK
  have h₁ : D.root = GibbsDepth.gibbsRoot K := by
    rw [← hm, GibbsDepth.gibbsRoot, LocalFilter.exp_smul_mat]
    unfold Gibbs.Energy.root Gibbs.CKG.W
    congr 2
    funext i
    rw [Gibbs.CKG.w, Complex.ofReal_exp]
    congr 1
    push_cast; ring
  refine ⟨(√D.Z)⁻¹, inv_pos.mpr hZ, ?_⟩
  rw [← h₁, BiasBound.root_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hZ.ne', Complex.ofReal_one,
    one_smul]

/-- **Decay in the branches of the measurement**, for the states `σ_z` on the sites. If the effect of the
label `z` is `a U† N N† U`, then the state of the branch is given by the matrix `branchMatrix G H N`. -/
theorem decays_branch {L R : ℕ} [NeZero L] {b : ℝ} {G : Scales L R} {H : Interaction L 2 R b}
    {N : Matrix (Word (Site L) 2) (Word (Reg L) 2) ℂ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : Clusters (id : Site L → Site L) Λ (branchMatrix G H N)) {I 𝒜 : Type*} [Fintype I]
    [DecidableEq I] [Fintype 𝒜] [DecidableEq 𝒜] (ℳ : Measurement (Word (Site L) 2) I 𝒜) (z : I → 𝒜) {a : ℝ}
    (hz : ℳ.M z = (a : ℂ) • ((frame G H)ᴴ * (N * Nᴴ) * frame G H)) :
    Decays (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) z) Λ := by
  obtain ⟨t, ht, hroot⟩ := exists_gibbsRoot_eq H.energy (energy_isHermitian H)
  set S := gibbsRoot (gibbsEnergy H.energy (energy_isHermitian H)) with hS
  set Φ := branchMatrix G H N with hΦ
  have hR : (GibbsDepth.gibbsRoot H.energy)ᴴ = GibbsDepth.gibbsRoot H.energy :=
    gibbsRoot_isHermitian (energy_isHermitian H)
  have hSS : S * S = (gibbsEnergy H.energy (energy_isHermitian H)).gibbs.mat := BiasBound.root_mul_root _
  -- the state is given by the matrix of the branch
  have e₁ : S * ℳ.M z * S = ((t * a * t : ℝ) : ℂ) • (Φ * Φᴴ) := by
    rw [hz, hroot, hΦ, branchMatrix, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hR]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    push_cast
    congr 1
    ring
  have hT : trace (Φ * Φᴴ) = (sqNorm Φ : ℂ) := by rw [trace_mul_comm, BranchLists.trace_gram]
  have e₂ : ℳ.law (gibbsEnergy H.energy (energy_isHermitian H)) z = t * a * t * sqNorm Φ := by
    rw [Measurement.law, ← hSS, Matrix.mul_assoc, trace_mul_comm, e₁, trace_smul, hT, smul_eq_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have e₃ : ∀ A : Op (Site L) 2, trace (ℳ.branch (gibbsEnergy H.energy (energy_isHermitian H)) z * A) =
      ((t * a * t * sqNorm Φ : ℝ) : ℂ)⁻¹ * (((t * a * t : ℝ) : ℂ) * expectOn Φ A) := fun A => by
    rw [Measurement.branch, e₂, e₁, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, smul_eq_mul,
      smul_eq_mul, expectOn, trace_mul_comm (Φ * Φᴴ), ← Matrix.mul_assoc A, trace_mul_comm (A * Φ),
      ← Matrix.mul_assoc]
  intro X Y A B l hA hB hA1 hB1 hd
  rw [e₃, e₃, e₃]
  by_cases h0 : t * a * t * sqNorm Φ = 0
  · rw [h0, Complex.ofReal_zero, _root_.inv_zero, zero_mul, zero_mul, zero_mul, sub_zero, norm_zero]
    positivity
  have hS0 : sqNorm Φ ≠ 0 := right_ne_zero_of_mul h0
  have ha0 : t * a * t ≠ 0 := left_ne_zero_of_mul h0
  have hSp : 0 < sqNorm Φ := lt_of_le_of_ne (sqNorm_nonneg Φ) hS0.symm
  have h₁ := h X Y A B l hA hB hA1 hB1 hd
  have c₁ : ((t * a * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha0
  have c₂ : (sqNorm Φ : ℂ) ≠ 0 := by exact_mod_cast hS0
  have e₄ : ∀ E : ℂ, ((t * a * t * sqNorm Φ : ℝ) : ℂ)⁻¹ * (((t * a * t : ℝ) : ℂ) * E) = E / sqNorm Φ :=
    fun E => by
    rw [Complex.ofReal_mul, mul_inv, mul_comm _ (sqNorm Φ : ℂ)⁻¹, mul_assoc, inv_mul_cancel_left₀ c₁,
      div_eq_inv_mul]
  have e₅ : expectOn Φ (A * B) / sqNorm Φ - expectOn Φ A / sqNorm Φ * (expectOn Φ B / sqNorm Φ) =
      (expectOn Φ (A * B) * sqNorm Φ - expectOn Φ A * expectOn Φ B) / (sqNorm Φ : ℂ) ^ 2 := by
    field_simp
  rw [e₄, e₄, e₄, e₅, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hSp.le,
    div_le_iff₀ (by positivity)]
  exact h₁

/-! ### The parameters -/

namespace BranchLists

/-- An exponent `h` with `C (Q + h)^(2 e) m^(g e) ≤ m^h` for all `m ≥ 2`. -/
theorem exists_exponent (Q g e : ℕ) : ∃ h : ℕ, 5 ≤ h ∧ ∀ m : ℕ, 2 ≤ m →
    (2048 * (10 * (Q + h + 1)) ^ 2 * m ^ g) ^ (e + 1) ≤ m ^ h := by
  obtain ⟨E, hE⟩ : ∃ E, E = e + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 10 * (Q + (g + 11) * E + 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = B + 40 * E + 1 := ⟨_, rfl⟩
  refine ⟨(g + 11) * E + 4 * E * j, ?_, fun m hm => ?_⟩
  · have h₁ : 1 ≤ E := by omega
    have h₂ : 11 ≤ (g + 11) * E := by nlinarith
    omega
  -- the polynomial factor
  have h₁ : 10 * (Q + ((g + 11) * E + 4 * E * j) + 1) ≤ 4 ^ j := by
    have h₂ : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    calc 10 * (Q + ((g + 11) * E + 4 * E * j) + 1) = B + 40 * E * j := by rw [hB]; ring
      _ ≤ (j + 1) * (j + 1) := by nlinarith
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul h₂ h₂
      _ = 4 ^ j := by rw [← mul_pow]; norm_num
  rw [← hE]
  calc (2048 * (10 * (Q + ((g + 11) * E + 4 * E * j) + 1)) ^ 2 * m ^ g) ^ E
      ≤ (2 ^ 11 * (4 ^ j) ^ 2 * m ^ g) ^ E := by gcongr; norm_num
    _ = (2 ^ (11 + 4 * j) * m ^ g) ^ E := by
        congr 2
        rw [pow_add, pow_mul 2 4 j, ← pow_mul, mul_comm j 2, pow_mul]
        norm_num
    _ ≤ (m ^ (11 + 4 * j) * m ^ g) ^ E := by gcongr
    _ = m ^ ((g + 11) * E + 4 * E * j) := by
        rw [← pow_add, ← pow_mul]
        congr 1; ring

theorem pow_ge_of_le {m a h x : ℕ} (hm : 2 ≤ m) (h₁ : h + x ≤ a) : x * m ^ h ≤ m ^ a := by
  have hx : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  calc x * m ^ h ≤ m ^ x * m ^ h := Nat.mul_le_mul_right _ (hx.trans (Nat.pow_le_pow_left hm x))
    _ = m ^ (h + x) := by rw [← pow_add, add_comm]
    _ ≤ m ^ a := Nat.pow_le_pow_right (by omega) h₁

end BranchLists

open BranchLists

/-- **The parameters.** The numbers `Q`, `c` are those of `exists_branch_clusters`, and `h₁`, `h₂` are the
powers in the bounds `Λ_i = m^{h_i}` of the two passes. Then there are a power `h₀` for the radius
`ρ = m^{h₀}` and a number `a₀`, such that for all `s`, `m`, `a` as in `UniformPassesAt` with `a ≥ a₀` the
conditions of `exists_branch_clusters` can be satisfied together with those of Lemma 3. Here `ζ₁`, `ζ₂` are
the numbers `ζ` of Lemma 3 for the two passes, with the separations `2` and `l₂`, and `d₁`, `d₂` bound the
diameters of the groups. Every polynomial of degree at most `e` in the numbers `m`, `d₁`, `l₂`, `d₂` with
small coefficients is at most `ρ`. -/
theorem exists_parameters (Q h₁ h₂ e : ℕ) {c : ℝ} (hc : 0 < c) : ∃ h₀ a₀ : ℕ, ∀ a s m : ℕ, a₀ ≤ a → 2 ≤ m →
    (a : ℝ) * Real.log m ≤ (s : ℝ) ^ (1 / 8 : ℝ) → (a : ℝ) ≤ Real.log s →
    10 * m ≤ m ^ h₀ ∧
    (Q * (m ^ h₀) ^ 9 : ℕ) * (6 * Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ))) ≤ 1 ∧
    (Q * (m ^ h₀) ^ 9 : ℕ) * Real.exp (-(c * (s * Real.log s))) ≤ 1 ∧
    ∃ (ζ₁ ζ₂ : ℝ) (d₁ l₂ d₂ : ℕ), 0 < ζ₁ ∧ ζ₁ ≤ 1 / 4 ∧ 0 < ζ₂ ∧ ζ₂ ≤ 1 / 4 ∧
      (Q * (m ^ h₀) ^ 9 : ℕ) * (2 * ζ₁ * Real.exp ((m : ℝ) ^ h₁)) ≤ 1 ∧
      (Q * (m ^ h₀) ^ 9 : ℕ) * (2 * ζ₂ * Real.exp ((m : ℝ) ^ h₂)) ≤ 1 ∧
      24 * 2 * (1 + Real.log (1 / ζ₁)) ≤ d₁ ∧ d₁ ≤ l₂ ∧ 2 ≤ l₂ ∧ 28 * l₂ * (1 + Real.log (1 / ζ₂)) ≤ d₂ ∧
      1 / (m : ℝ) ^ a ≤ (1 / (6 * 10 ^ 6) / (l₂ : ℝ) ^ 2) ^ 4 ∧ (m + d₁ + l₂ + d₂ + 2) ^ e ≤ m ^ h₀ := by
  obtain ⟨h₀, hh₀, hpow⟩ := exists_exponent Q (h₁ + h₂ + 2) e
  refine ⟨h₀, 9 * h₀ + 6 * Q + 91 + ⌈1 / c⌉₊, fun a s m ha hm hs hs' => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hma : Real.exp (-((a : ℝ) * Real.log m)) = 1 / (m : ℝ) ^ a := by
    rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hm0, Real.rpow_natCast, one_div]
  have hma0 : (0 : ℝ) < (m : ℝ) ^ a := by positivity
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · rw [Nat.cast_zero, Real.log_zero] at hs'
      have : a ≤ 0 := by exact_mod_cast hs'
      omega
    · exact h
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 10 * m ≤ m ^ 4 * m := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hm 4))
      _ = m ^ 5 := by ring
      _ ≤ m ^ h₀ := Nat.pow_le_pow_right (by omega) hh₀
  · have h₃ : 6 * Q * m ^ (9 * h₀) ≤ m ^ a := pow_ge_of_le hm (by omega)
    have h₄ : Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ)) ≤ 1 / (m : ℝ) ^ a := by
      rw [← hma]; exact Real.exp_le_exp.mpr (by linarith)
    calc ((Q * (m ^ h₀) ^ 9 : ℕ) : ℝ) * (6 * Real.exp (-(s : ℝ) ^ (1 / 8 : ℝ)))
        ≤ ((Q * (m ^ h₀) ^ 9 : ℕ) : ℝ) * (6 * (1 / (m : ℝ) ^ a)) := by gcongr
      _ = ((6 * Q * m ^ (9 * h₀) : ℕ) : ℝ) / (m : ℝ) ^ a := by
          rw [mul_comm 9 h₀, pow_mul]; push_cast; ring
      _ ≤ 1 := by
          rw [div_le_one hma0]
          exact_mod_cast h₃
  · have h₃ : Q * m ^ (9 * h₀) ≤ m ^ a := pow_ge_of_le hm (by omega)
    have h₄ : (a : ℝ) * Real.log m ≤ c * (s * Real.log s) := by
      have h₅ : (s : ℝ) ^ (1 / 8 : ℝ) ≤ s := by
        calc (s : ℝ) ^ (1 / 8 : ℝ) ≤ (s : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hsR (by norm_num)
          _ = s := Real.rpow_one _
      have h₆ : 1 ≤ c * a := by
        have h₇ : 1 / c ≤ a := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / c⌉₊ ≤ a))
        calc 1 = c * (1 / c) := by field_simp
          _ ≤ c * a := by gcongr
      calc (a : ℝ) * Real.log m ≤ s := hs.trans h₅
        _ ≤ c * a * s := le_mul_of_one_le_left (by linarith) h₆
        _ = c * (s * a) := by ring
        _ ≤ c * (s * Real.log s) := by gcongr
    calc ((Q * (m ^ h₀) ^ 9 : ℕ) : ℝ) * Real.exp (-(c * (s * Real.log s)))
        ≤ ((Q * (m ^ h₀) ^ 9 : ℕ) : ℝ) * (1 / (m : ℝ) ^ a) := by
          rw [← hma]; gcongr
      _ = ((Q * m ^ (9 * h₀) : ℕ) : ℝ) / (m : ℝ) ^ a := by
          rw [mul_comm 9 h₀, pow_mul]; push_cast; ring
      _ ≤ 1 := by
          rw [div_le_one hma0]
          exact_mod_cast h₃
  · -- the numbers of Lemma 3
    set Z : ℝ := 4 * (Q + 1) * (m : ℝ) ^ (9 * h₀) with hZ
    have hp : (1 : ℝ) ≤ (m : ℝ) ^ (9 * h₀) := one_le_pow₀ hm1
    have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hZ4 : 4 ≤ Z := by rw [hZ]; nlinarith
    have hZ0 : 0 < Z := by linarith
    set U : ℕ := 10 * (Q + h₀ + 1) with hU
    have hlogZ : Real.log Z ≤ 4 * (Q + 1) + 9 * h₀ * m := by
      have e₁ : Real.log Z = Real.log (4 * (Q + 1)) + (9 * h₀ : ℕ) * Real.log m := by
        rw [hZ, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have e₂ : Real.log (4 * ((Q : ℝ) + 1)) ≤ 4 * (Q + 1) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have e₃ : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
      rw [e₁]
      push_cast
      have : (9 * (h₀ : ℝ)) * Real.log m ≤ 9 * h₀ * m := by gcongr
      linarith
    -- one number for each pass
    have key : ∀ h : ℕ, ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 4 ∧
        (Q * (m ^ h₀) ^ 9 : ℕ) * (2 * ζ * Real.exp ((m : ℝ) ^ h)) ≤ 1 ∧
        1 + Real.log (1 / ζ) ≤ (U * m ^ (h + 1) : ℕ) := by
      intro h
      refine ⟨Real.exp (-(m : ℝ) ^ h) / Z, by positivity, ?_, ?_, ?_⟩
      · rw [div_le_div_iff₀ hZ0 (by norm_num), one_mul]
        have : Real.exp (-(m : ℝ) ^ h) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := pow_nonneg hm0.le h; linarith)
        linarith
      · have e₁ : ((Q * (m ^ h₀) ^ 9 : ℕ) : ℝ) *
            (2 * (Real.exp (-(m : ℝ) ^ h) / Z) * Real.exp ((m : ℝ) ^ h)) =
              2 * Q * (m : ℝ) ^ (9 * h₀) / Z := by
          have : Real.exp (-(m : ℝ) ^ h) * Real.exp ((m : ℝ) ^ h) = 1 := by rw [← Real.exp_add]; simp
          calc _ = 2 * Q * ((m : ℝ) ^ h₀) ^ 9 / Z *
                (Real.exp (-(m : ℝ) ^ h) * Real.exp ((m : ℝ) ^ h)) := by push_cast; ring
            _ = _ := by rw [this, mul_one, mul_comm 9 h₀, pow_mul]
        rw [e₁, div_le_one hZ0, hZ]
        have : (0 : ℝ) ≤ (m : ℝ) ^ (9 * h₀) := by positivity
        nlinarith
      · have e₁ : Real.log (1 / (Real.exp (-(m : ℝ) ^ h) / Z)) = (m : ℝ) ^ h + Real.log Z := by
          rw [one_div_div, Real.log_div hZ0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
        rw [e₁]
        have hp1 : (1 : ℝ) ≤ (m : ℝ) ^ (h + 1) := one_le_pow₀ hm1
        have hp2 : (m : ℝ) ^ h ≤ (m : ℝ) ^ (h + 1) := pow_le_pow_right₀ hm1 (Nat.le_succ _)
        have hp3 : (m : ℝ) ≤ (m : ℝ) ^ (h + 1) := by
          calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ hm1 (by omega)
        have hh : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg _
        have q₁ : 4 * ((Q : ℝ) + 1) ≤ 4 * (Q + 1) * (m : ℝ) ^ (h + 1) :=
          le_mul_of_one_le_right (by positivity) hp1
        have q₂ : 9 * (h₀ : ℝ) * m ≤ 9 * h₀ * (m : ℝ) ^ (h + 1) := by gcongr
        calc 1 + ((m : ℝ) ^ h + Real.log Z) ≤ (2 + 4 * (Q + 1) + 9 * h₀) * (m : ℝ) ^ (h + 1) := by linarith
          _ ≤ (10 * (Q + h₀ + 1)) * (m : ℝ) ^ (h + 1) := by gcongr; linarith
          _ = _ := by rw [hU]; push_cast; ring
    obtain ⟨ζ₁, z₁, z₂, z₃, z₄⟩ := key h₁
    obtain ⟨ζ₂, y₁, y₂, y₃, y₄⟩ := key h₂
    have hU1 : 10 ≤ U := by omega
    have hmp : ∀ h : ℕ, 1 ≤ m ^ h := fun h => Nat.one_le_pow _ _ (by omega)
    obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = 48 * (U * m ^ (h₁ + 1)) := ⟨_, rfl⟩
    obtain ⟨d₂, hd₂⟩ : ∃ d₂, d₂ = 28 * d₁ * (U * m ^ (h₂ + 1)) := ⟨_, rfl⟩
    have hd2 : 2 ≤ d₁ := by
      rw [hd₁]
      have := Nat.mul_le_mul hU1 (hmp (h₁ + 1))
      omega
    -- the sum of all numbers
    have hsum : m + d₁ + d₁ + d₂ + 2 ≤ 2048 * U ^ 2 * m ^ (h₁ + h₂ + 2) := by
      have w₁ : m ^ (h₁ + 1) ≤ m ^ (h₁ + h₂ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have w₂ : m ≤ m ^ (h₁ + h₂ + 2) := by
        calc m = m ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      have w₃ : U ≤ U ^ 2 := by nlinarith
      have w₄ : 1 ≤ U ^ 2 := by nlinarith
      have w₅ : U * m ^ (h₁ + 1) ≤ U ^ 2 * m ^ (h₁ + h₂ + 2) := Nat.mul_le_mul w₃ w₁
      have w₆ : m ≤ U ^ 2 * m ^ (h₁ + h₂ + 2) := w₂.trans (Nat.le_mul_of_pos_left _ w₄)
      have w₇ : d₂ = 1344 * (U ^ 2 * m ^ (h₁ + h₂ + 2)) := by
        rw [hd₂, hd₁]; ring
      have w₈ : 2 ≤ U ^ 2 * m ^ (h₁ + h₂ + 2) := hm.trans w₆
      have w₉ : 2048 * U ^ 2 * m ^ (h₁ + h₂ + 2) = 2048 * (U ^ 2 * m ^ (h₁ + h₂ + 2)) := by ring
      rw [w₇, hd₁, w₉]
      omega
    have hpow' := hpow m hm
    have hle : (m + d₁ + d₁ + d₂ + 2) ^ (e + 1) ≤ m ^ h₀ := (Nat.pow_le_pow_left hsum _).trans hpow'
    have hone : 1 ≤ m + d₁ + d₁ + d₂ + 2 := by omega
    have hd₁le : d₁ ≤ m ^ h₀ := by
      refine le_trans ?_ hle
      calc d₁ ≤ m + d₁ + d₁ + d₂ + 2 := by omega
        _ = (m + d₁ + d₁ + d₂ + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hone (by omega)
    refine ⟨ζ₁, ζ₂, d₁, d₁, d₂, z₁, z₂, y₁, y₂, z₃, y₃, ?_, le_rfl, hd2, ?_, ?_, ?_⟩
    · rw [hd₁]; push_cast at z₄ ⊢; linarith
    · rw [hd₂]
      push_cast at y₄ ⊢
      have : (0 : ℝ) ≤ 28 * d₁ := by positivity
      exact mul_le_mul_of_nonneg_left y₄ this
    · have hdpos : (0 : ℝ) < d₁ := by exact_mod_cast (by omega : 0 < d₁)
      have w₁ : ((6 * 10 ^ 6 * d₁ ^ 2) ^ 4 : ℕ) ≤ m ^ a := by
        calc (6 * 10 ^ 6 * d₁ ^ 2) ^ 4 = (6 * 10 ^ 6) ^ 4 * d₁ ^ 8 := by ring
          _ ≤ 2 ^ 91 * (m ^ h₀) ^ 8 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hd₁le 8)
          _ ≤ m ^ 91 * (m ^ h₀) ^ 8 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm 91)
          _ = m ^ (91 + h₀ * 8) := by rw [← pow_mul, ← pow_add]
          _ ≤ m ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      have e₁ : (1 / (6 * 10 ^ 6) / (d₁ : ℝ) ^ 2) ^ 4 = 1 / ((6 * 10 ^ 6 * d₁ ^ 2) ^ 4 : ℕ) := by
        rw [div_div, div_pow, one_pow]
        push_cast
        ring
      rw [e₁]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast w₁
    · exact (Nat.pow_le_pow_right hone (Nat.le_succ e)).trans hle

end LocalExpectations
