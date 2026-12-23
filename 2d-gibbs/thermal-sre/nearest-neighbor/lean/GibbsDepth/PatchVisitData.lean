import GibbsDepth.PatchVisitDefs

/-!
# The data of one visit

The parameters of the graded codes of a visit (`PatchVisit.noiseAmp`, `CircuitVisits.relDev`,
`PatchVisit.newDev₀`, `PatchVisit.newDev₁`) under the hypotheses of `CircuitVisits.PatchVisitStatement`,
and their extension from the region `I` to the patch `V`, where the graded transport is stated.

* `gradedDens_old`, `gradedDens_new`: the graded densities of the codes are the graded one-site matrices
  `oldOne` and `newOne` of `GradedTransport`.
* `gradedData_visit`: `GradedData` for the old and the new parameters up to every `τ ≤ X`, for `X ≥ 2 q³`,
  and the amplitudes of the noise are at most `X^(-10)`. `spread_le_one`: the spread is at most one.
* `exists_patch_data`: storage sites, letters and centers on the patch that extend those of the region, with
  the hypotheses of `GradedTransport.GradedTransportStatement` and the graded inputs of the transport as
  products of the graded densities of the codes.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace VisitData
open Transport ProductLaws LocalReplacement GradedTransport GradedGram CircuitVisits PatchVisit LetterFrames

/-! ### Matrices near a noisy letter -/

section Near
variable {q : ℕ} [NeZero q]

theorem ofReal_smul_isHermitian {A : Matrix (Fin q) (Fin q) ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem single_isHermitian (w : Fin q) : (Matrix.single w w (1 : ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_single, star_one]

theorem trace_letter (w : Fin q) : trace (Matrix.single w w (1 : ℂ)) = 1 := by
  rw [trace_single_eq_same]

/-- The deviation of the maximally mixed state from a letter has the norm `1 - 1/q`. -/
theorem norm_R0_le (hq : 2 ≤ q) (w : Fin q) : ‖R0 w‖ ≤ 1 - (q : ℝ)⁻¹ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (q : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have e : R0 w = diagonal fun i => (((q : ℝ)⁻¹ - if i = w then 1 else 0 : ℝ) : ℂ) := by
    ext i j
    rw [R0, Matrix.sub_apply, Matrix.smul_apply, one_apply, single_apply, diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = w
      · simp [hi]
      · simp [hi, Ne.symm hi]
    · have h2 : ¬ (w = i ∧ w = j) := fun h => hij (h.1.symm.trans h.2)
      simp [hij, h2]
  rw [e, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun i => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  split_ifs
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [sub_zero, abs_of_pos h1]; linarith

/-- The noisy letter is the letter with the deviation `δ (1/q - |w⟩⟨w|)`. -/
theorem noisyLetter_eq (δ : ℝ) (w : Fin q) : noisyLetter δ w = Matrix.single w w 1 + (δ : ℂ) • R0 w := by
  rw [noisyLetter, R0]
  push_cast
  module

/-- A matrix near a noisy letter with the noise rate `δ` is within `δ` of the letter. -/
theorem norm_sub_letter_le (hq : 2 ≤ q) {A : Matrix (Fin q) (Fin q) ℂ} {δ : ℝ} (hδ : 0 ≤ δ) {w : Fin q}
    (h : ‖A - noisyLetter δ w‖ ≤ δ / (32 * q ^ 2)) : ‖A - Matrix.single w w 1‖ ≤ δ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have e : A - Matrix.single w w 1 = (A - noisyLetter δ w) + (δ : ℂ) • R0 w := by
    rw [noisyLetter_eq]; abel
  have h1 : ‖(δ : ℂ) • R0 w‖ ≤ δ * (1 - (q : ℝ)⁻¹) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (norm_R0_le hq w) hδ
  have h2 : δ / (32 * q ^ 2) ≤ δ * (q : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hδ (by linarith : (0 : ℝ) ≤ q),
      mul_nonneg (mul_nonneg hδ (by linarith : (0 : ℝ) ≤ q)) (by linarith : (0 : ℝ) ≤ (q : ℝ) - 1)]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The relative deviation of a matrix near a noisy letter is near `1/q - |w⟩⟨w|`. -/
theorem norm_relative_sub_le {A : Matrix (Fin q) (Fin q) ℂ} {δ : ℝ} (hδ : 0 < δ) {w : Fin q}
    (h : ‖A - noisyLetter δ w‖ ≤ δ / (32 * q ^ 2)) :
    ‖((δ : ℂ))⁻¹ • (A - Matrix.single w w 1) - R0 w‖ ≤ 1 / (32 * q ^ 2) := by
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have e : ((δ : ℂ))⁻¹ • (A - Matrix.single w w 1) - R0 w = ((δ : ℂ))⁻¹ • (A - noisyLetter δ w) := by
    rw [noisyLetter_eq, ← sub_sub, smul_sub _ (A - _), smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  calc δ⁻¹ * ‖A - noisyLetter δ w‖ ≤ δ⁻¹ * (δ / (32 * q ^ 2)) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hδ).le
    _ = _ := by field_simp

/-- **The new centers** are the old ones with the mean move `σ H`. -/
theorem exists_nextCenter {I : Type*} (m : ℕ) (c₀ : I → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ)
    (a : I → Fin q × Fin q) (x : I) : ∃ H : Matrix (Fin q) (Fin q) ℂ, H.IsHermitian ∧ trace H = 0 ∧ ‖H‖ ≤ 1 ∧
      nextCenter m c₀ σ a x = c₀ x + (σ : ℂ) • H := by
  have hlaw : ∑ z, (labelLaw q m (a x) z : ℂ) = 1 := by exact_mod_cast sum_labelLaw (m := m) (a x)
  refine ⟨∑ z, (labelLaw q m (a x) z : ℂ) • simplex z, ?_, ?_, ?_, ?_⟩
  · rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun z _ => ofReal_smul_isHermitian (simplex_isHermitian z) _
  · rw [trace_sum]
    exact sum_eq_zero fun z _ => by rw [trace_smul, trace_simplex, smul_zero]
  · refine (norm_sum_le _ _).trans ?_
    rw [← sum_labelLaw (q := q) (m := m) (a x)]
    refine sum_le_sum fun z _ => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (labelLaw_pos _ _).le]
    exact mul_le_of_le_one_right (labelLaw_pos _ _).le (norm_simplex_le z)
  · rw [nextCenter, smul_sum]
    simp only [smul_add, sum_add_distrib, ← sum_smul, hlaw, one_smul]
    congr 1
    exact sum_congr rfl fun z _ => smul_comm _ _ _

end Near

/-! ### The data of the graded vectors -/

section Region
variable {q : ℕ} [NeZero q] {I : Type*} [DecidableEq I] {U : Finset I} {w : I → Fin q} {δ : I → ℝ}
  {c₀ τ' : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ}

/-- **The graded old density** of a visit is the graded old basis of the transport. -/
theorem gradedDens_old {x : I} (hx : x ∉ U) (hδ : 0 < δ x) (t : ℂ) (z : Fin q × Fin q) :
    gradedDens U w (noiseAmp U δ) (relDev w δ c₀ σ) 0 t x z = oldOne w c₀ σ x z t := by
  have h1 : ((√(δ x) : ℝ) : ℂ) ^ 2 = δ x := by rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.le]
  have h2 : (δ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  rw [gradedDens, if_neg hx, noiseAmp, if_neg hx, mul_pow, h1, Pi.zero_apply, Pi.zero_apply, smul_zero,
    add_zero, relDev, smul_smul, mul_assoc, mul_inv_cancel₀ h2, mul_one, oldOne, pureP]

/-- **The graded new density** of a visit is the graded new density of the transport. -/
theorem gradedDens_new {x : I} (hx : x ∉ U) (hδ : 0 < δ x) (t : ℂ) (z : Fin q × Fin q) :
    gradedDens U w (noiseAmp U δ) (newDev₀ w δ τ') (newDev₁ δ σ') t x z = newOne w τ' σ' x z t := by
  have h1 : ((√(δ x) : ℝ) : ℂ) ^ 2 = δ x := by rw [← Complex.ofReal_pow, Real.sq_sqrt hδ.le]
  have h2 : (δ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  rw [gradedDens, if_neg hx, noiseAmp, if_neg hx, mul_pow, h1, newDev₀, newDev₁, newOne, pureP, smul_add,
    smul_smul, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ h2, mul_one, ← add_assoc]
  congr 2
  field_simp

/-- The numbers of `GradedData`, for `X ≥ 2 q³`. -/
theorem noise_small {X : ℕ} {d τ : ℝ} (hX : 2 * q ^ 3 ≤ X) (hτ : 0 ≤ τ) (hτX : τ ≤ X)
    (hd : d ≤ (X : ℝ) ^ (-20 : ℝ)) : 2 * (q : ℝ) ^ 3 * (τ ^ 2 * d) ≤ 1 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hX' : 2 * (q : ℝ) ^ 3 ≤ X := by exact_mod_cast hX
  have hX1 : (1 : ℝ) ≤ X := by
    have : 1 ≤ X := le_trans (Nat.mul_pos two_pos (pow_pos hq0 3)) hX
    exact_mod_cast this
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : (X : ℝ) ^ (-20 : ℝ) ≤ ((X : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have h2 : τ ^ 2 * d ≤ (X : ℝ) ^ 2 * ((X : ℝ) ^ 3)⁻¹ :=
    (mul_le_mul_of_nonneg_left (hd.trans h1) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ hτX 2) (by positivity))
  calc 2 * (q : ℝ) ^ 3 * (τ ^ 2 * d) ≤ X * ((X : ℝ) ^ 2 * ((X : ℝ) ^ 3)⁻¹) := by
        refine mul_le_mul_of_nonneg hX' h2 (by positivity) (by positivity)
    _ = 1 := by field_simp

/-- A center moved by at most the spread stays near the noisy letter. -/
theorem norm_center_add_sub_le {d : ℝ} {b : Fin q} {A H : Matrix (Fin q) (Fin q) ℂ} (hσ : 0 ≤ σ)
    (hA : ‖A - noisyLetter d b‖ ≤ d / (64 * q ^ 2)) (hσd : σ ≤ d / (64 * q ^ 2)) (hH : ‖H‖ ≤ 1) :
    ‖A + (σ : ℂ) • H - noisyLetter d b‖ ≤ d / (32 * q ^ 2) := by
  have h1 : ‖(σ : ℂ) • H‖ ≤ σ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ]
    exact mul_le_of_le_one_right hσ hH
  have e : d / (32 * (q : ℝ) ^ 2) = d / (64 * q ^ 2) + d / (64 * q ^ 2) := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    field_simp
    ring
  rw [add_sub_right_comm, e]
  exact (norm_add_le _ _).trans (add_le_add hA (h1.trans hσd))

omit [DecidableEq I] in
/-- The spread of a visit is at most one, if there is a site that is not a storage site. -/
theorem spread_le_one {X : ℕ} (hX : 1 ≤ X) (hU : ∃ x, x ∉ U)
    (hδ : ∀ x, x ∉ U → 0 < δ x ∧ δ x ≤ (X : ℝ) ^ (-20 : ℝ) ∧
      ‖c₀ x - noisyLetter (δ x) (w x)‖ ≤ δ x / (64 * q ^ 2) ∧ σ ≤ δ x / (64 * q ^ 2)) : σ ≤ 1 := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨h0, h1, -, h2⟩ := hδ x hx
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h3 : (X : ℝ) ^ (-20 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hX) (by norm_num)
  refine h2.trans ((div_le_one (by positivity)).mpr ?_)
  nlinarith [one_le_pow₀ hq1 (n := 2)]

/-- **The data of the graded vectors of a visit.** For `X ≥ 2 q³` the old and the new parameters satisfy
`GradedData` up to every `τ ≤ X`, and the amplitudes of the noise are at most `X^(-10)`. The hypotheses are
those of `CircuitVisits.PatchVisitStatement`. -/
theorem gradedData_visit (hq : 2 ≤ q) {X m : ℕ} {a : I → Fin q × Fin q} {τ : ℝ} (hX : 2 * q ^ 3 ≤ X)
    (hτ : 0 ≤ τ) (hτX : τ ≤ X) (hc₀ : ∀ x, (c₀ x).IsHermitian ∧ trace (c₀ x) = 1)
    (hδ : ∀ x, x ∉ U → 0 < δ x ∧ δ x ≤ (X : ℝ) ^ (-20 : ℝ) ∧
      ‖c₀ x - noisyLetter (δ x) (w x)‖ ≤ δ x / (64 * q ^ 2) ∧ σ ≤ δ x / (64 * q ^ 2))
    (hσ : 0 < σ) (hσ' : 0 < σ') (hσσ' : σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ) :
    GradedData U w (noiseAmp U δ) (relDev w δ c₀ σ) 0 τ ∧
      GradedData U w (noiseAmp U δ) (newDev₀ w δ (nextCenter m c₀ σ a)) (newDev₁ δ σ') τ ∧
      ∀ x, |noiseAmp U δ x| ≤ (X : ℝ) ^ (-10 : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hX1 : (1 : ℝ) ≤ X := by
    have : 1 ≤ X := le_trans (Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne q)) 3)) hX
    exact_mod_cast this
  have hX0 : (0 : ℝ) < X := by linarith
  have heta : ∀ x ∉ U, 2 * (q : ℝ) ^ 3 * (τ * noiseAmp U δ x) ^ 2 ≤ 1 := fun x hx => by
    rw [noiseAmp, if_neg hx, mul_pow, Real.sq_sqrt (hδ x hx).1.le]
    exact noise_small hX hτ hτX (hδ x hx).2.1
  have hinv : ∀ x, ((δ x : ℂ))⁻¹ = (((δ x)⁻¹ : ℝ) : ℂ) := fun x => (Complex.ofReal_inv _).symm
  refine ⟨⟨heta, fun x hx z => ?_, fun x hx z => ?_, fun x _ z => isHermitian_zero, fun x hx z => ?_,
    fun x _ z => trace_zero _ _⟩, ⟨heta, fun x hx z => ?_, fun x hx z => ?_, fun x _ z => ?_,
    fun x hx z => ?_, fun x _ z => ?_⟩, fun x => ?_⟩
  · -- the old deviations
    obtain ⟨h0, -, h1, h2⟩ := hδ x hx
    have h3 := norm_relative_sub_le h0 (norm_center_add_sub_le hσ.le h1 h2 (norm_simplex_le z))
    rw [add_sub_right_comm] at h3
    rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero, add_zero, relDev]
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [pow_pos hq0 2]
  · rw [relDev, hinv]
    exact ofReal_smul_isHermitian (((hc₀ x).1.sub (single_isHermitian _)).add
      (ofReal_smul_isHermitian (simplex_isHermitian z) _)) _
  · rw [relDev, trace_smul, trace_add, trace_sub, (hc₀ x).2, trace_letter, trace_smul, trace_simplex,
      smul_zero, sub_self, add_zero, smul_zero]
  · -- the new deviations
    obtain ⟨h0, -, h1, h2⟩ := hδ x hx
    obtain ⟨H, -, -, hH, e⟩ := exists_nextCenter m c₀ σ a x
    have h3 := norm_relative_sub_le h0 (norm_center_add_sub_le hσ.le h1 h2 hH)
    rw [← e] at h3
    have h4 : ‖newDev₁ δ σ' x z‖ ≤ (δ x)⁻¹ * ((X : ℝ)⁻¹ * (δ x / (64 * q ^ 2))) := by
      rw [newDev₁, norm_smul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hσ'.le]
      refine (mul_le_of_le_one_right (by positivity) (norm_simplex_le z)).trans ?_
      refine mul_le_mul_of_nonneg_left (hσσ'.trans (mul_le_mul ?_ h2 hσ.le (by positivity))) (by positivity)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h5 : τ * ‖newDev₁ δ σ' x z‖ ≤ 1 / (64 * q ^ 2) := by
      refine (mul_le_mul hτX h4 (norm_nonneg _) hX0.le).trans (le_of_eq ?_)
      field_simp
    refine (mul_le_mul_of_nonneg_left (add_le_add h3 h5) (by positivity)).trans ?_
    have e2 : 8 * (q : ℝ) ^ 2 * (1 / (32 * q ^ 2) + 1 / (64 * q ^ 2)) = 3 / 8 := by
      field_simp
      norm_num
    rw [e2]
    norm_num
  · obtain ⟨H, hH, -, -, e⟩ := exists_nextCenter m c₀ σ a x
    rw [newDev₀, hinv, e]
    exact ofReal_smul_isHermitian
      (((hc₀ x).1.add (ofReal_smul_isHermitian hH _)).sub (single_isHermitian _)) _
  · rw [newDev₁, hinv, ← Complex.ofReal_mul]
    exact ofReal_smul_isHermitian (simplex_isHermitian z) _
  · obtain ⟨H, -, hH, -, e⟩ := exists_nextCenter m c₀ σ a x
    rw [newDev₀, e, trace_smul, trace_sub, trace_add, (hc₀ x).2, trace_letter, trace_smul, hH, smul_zero,
      add_zero, sub_self, smul_zero]
  · rw [newDev₁, trace_smul, trace_simplex, smul_zero]
  · -- the amplitudes
    have h1 : (0 : ℝ) ≤ (X : ℝ) ^ (-10 : ℝ) := Real.rpow_nonneg hX0.le _
    rw [noiseAmp]
    split_ifs with hx
    · rwa [abs_zero]
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.mpr ⟨h1, (hδ x hx).2.1.trans (le_of_eq ?_)⟩
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      norm_num

end Region

/-! ### The extension of the data to the patch -/

section Patch
variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V] {I : Finset V} {U : Finset I}
  {w : I → Fin q} {δ : I → ℝ} {c₀ : I → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ}

omit [Fintype V] in
/-- Extension of a function by a constant. -/
theorem exists_extension {M : Type*} (f : I → M) (b : M) :
    ∃ g : V → M, (∀ x : I, g x = f x) ∧ ∀ x ∉ I, g x = b :=
  ⟨fun x => if h : x ∈ I then f ⟨x, h⟩ else b, fun x => dif_pos x.2, fun _ hx => dif_neg hx⟩

/-- The input of the graded transport, restricted to the region, for densities that agree there. -/
theorem restrict_gdens {U' : Finset V} (hU : ∀ x : I, (x : V) ∈ U' ↔ x ∈ U)
    {one : V → Fin q × Fin q → ℂ → Matrix (Fin q) (Fin q) ℂ}
    {ξ : I → Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ}
    {z : I → Fin q × Fin q} {t : ℂ} (h₁ : ∀ x ∈ U, ξ x (z x) = (q : ℂ)⁻¹ • 1)
    (h₂ : ∀ x ∉ U, ξ x (z x) = one x (z x) t) :
    restrict I (gdens U' I one z t) = productOp fun x => ξ x (z x) := by
  rw [gdens, restrict_prodDens subset_rfl]
  refine congrArg productOp (funext fun x => ?_)
  rw [if_pos x.2, gsite]
  by_cases hx : x ∈ U
  · rw [if_pos ((hU x).mpr hx), h₁ x hx]
  · rw [if_neg fun h => hx ((hU x).mp h), dif_pos x.2, h₂ x hx]

/-- **The extension of the data of a visit to the patch.** The storage sites `U'`, the letters `v` and the
centers `cV`, `τV` on the patch `V` extend those on the region `I` and satisfy the hypotheses of
`GradedTransport.GradedTransportStatement`; the graded inputs of the transport are the products of the graded
densities of the codes. -/
theorem exists_patch_data (hq : 2 ≤ q) {X m : ℕ} {a : I → Fin q × Fin q}
    (hc₀ : ∀ x, (c₀ x).IsHermitian ∧ trace (c₀ x) = 1)
    (hδ : ∀ x, x ∉ U → 0 < δ x ∧ δ x ≤ (X : ℝ) ^ (-20 : ℝ) ∧
      ‖c₀ x - noisyLetter (δ x) (w x)‖ ≤ δ x / (64 * q ^ 2) ∧ σ ≤ δ x / (64 * q ^ 2)) (hσ : 0 < σ) :
    ∃ (U' : Finset V) (v : V → Fin q) (cV τV : V → Matrix (Fin q) (Fin q) ℂ),
      -- the extension
      U' ⊆ I ∧ (∀ x : I, (x : V) ∈ U' ↔ x ∈ U) ∧
      (∀ x : I, v x = w x ∧ cV x = c₀ x ∧ τV x = nextCenter m c₀ σ a x) ∧
      -- the hypotheses of the graded transport
      (∀ x ∈ I, x ∉ U' → ‖cV x - pureP v x‖ ≤ (X : ℝ) ^ (-20 : ℝ) ∧
        ‖τV x - pureP v x‖ ≤ (X : ℝ) ^ (-20 : ℝ)) ∧
      (∀ x : I, τV x = nextCenter m (fun y : I => cV y) σ a x) ∧
      (∀ x, (cV x).IsHermitian ∧ trace (cV x) = 1) ∧
      -- the graded inputs
      (∀ (z : I → Fin q × Fin q) (t : ℂ), restrict I (gdens U' I (oldOne v cV σ) z t) =
        productOp fun x => gradedDens U w (noiseAmp U δ) (relDev w δ c₀ σ) 0 t x (z x)) ∧
      ∀ (σ' : ℝ) (z : I → Fin q × Fin q) (t : ℂ), restrict I (gdens U' I (newOne v τV σ') z t) =
        productOp fun x => gradedDens U w (noiseAmp U δ) (newDev₀ w δ (nextCenter m c₀ σ a)) (newDev₁ δ σ') t
          x (z x) := by
  obtain ⟨v, hv, -⟩ := exists_extension (V := V) w 0
  obtain ⟨cV, hcV, hcV'⟩ := exists_extension (V := V) c₀ (Matrix.single 0 0 1)
  obtain ⟨τV, hτV, -⟩ := exists_extension (V := V) (nextCenter m c₀ σ a) 0
  have hU : ∀ x : I, (x : V) ∈ U.map (Function.Embedding.subtype (· ∈ I)) ↔ x ∈ U := fun x =>
    mem_map' (Function.Embedding.subtype (· ∈ I))
  refine ⟨U.map (Function.Embedding.subtype (· ∈ I)), v, cV, τV, fun x hx => ?_, hU,
    fun x => ⟨hv x, hcV x, hτV x⟩, fun x hx hxU => ?_, fun x => ?_, fun x => ?_, fun z t => ?_,
    fun σ' z t => ?_⟩
  · obtain ⟨u, -, rfl⟩ := mem_map.mp hx
    exact u.2
  · have hxU' : (⟨x, hx⟩ : I) ∉ U := fun h => hxU ((hU ⟨x, hx⟩).mpr h)
    obtain ⟨h0, h1, h2, h3⟩ := hδ ⟨x, hx⟩ hxU'
    obtain ⟨H, -, -, hH, e⟩ := exists_nextCenter m c₀ σ a ⟨x, hx⟩
    have h4 := norm_center_add_sub_le hσ.le h2 h3 (H := 0) (by rw [norm_zero]; exact zero_le_one)
    have h5 := norm_center_add_sub_le hσ.le h2 h3 hH
    rw [smul_zero, add_zero] at h4
    rw [← e] at h5
    rw [pureP, show v x = w ⟨x, hx⟩ from hv ⟨x, hx⟩, show cV x = c₀ ⟨x, hx⟩ from hcV ⟨x, hx⟩,
      show τV x = nextCenter m c₀ σ a ⟨x, hx⟩ from hτV ⟨x, hx⟩]
    exact ⟨(norm_sub_letter_le hq h0.le h4).trans h1, (norm_sub_letter_le hq h0.le h5).trans h1⟩
  · rw [hτV x, show (fun y : I => cV y) = c₀ from funext hcV]
  · by_cases hx : x ∈ I
    · rw [show cV x = c₀ ⟨x, hx⟩ from hcV ⟨x, hx⟩]
      exact hc₀ _
    · rw [hcV' x hx]
      exact ⟨single_isHermitian _, trace_letter _⟩
  · refine restrict_gdens hU (ξ := gradedDens U w (noiseAmp U δ) (relDev w δ c₀ σ) 0 t)
      (fun x hx => by rw [gradedDens, if_pos hx]) fun x hx => ?_
    rw [gradedDens_old hx (hδ x hx).1, oldOne, oldOne, pureP, pureP, hv, hcV]
  · refine restrict_gdens hU
      (ξ := gradedDens U w (noiseAmp U δ) (newDev₀ w δ (nextCenter m c₀ σ a)) (newDev₁ δ σ') t)
      (fun x hx => by rw [gradedDens, if_pos hx]) fun x hx => ?_
    rw [gradedDens_new hx (hδ x hx).1, newOne, newOne, pureP, pureP, hv, hτV]

end Patch

end VisitData
end GibbsDepth
