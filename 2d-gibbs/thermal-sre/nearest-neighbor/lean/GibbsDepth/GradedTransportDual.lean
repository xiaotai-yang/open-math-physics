import GibbsDepth.GradedTransport

/-!
# Graded transport: the coordinates in the graded old basis

Parts (c), (c'), (c''), (e) of `GradedTransport.GradedTransportStatement`. The old basis at a site is
`P + t² (c₀ - P + σ H_b)`. Its dual functionals have a pole of order two at `t = 0`.

* `dualT`: the graded dual matrices. `trace_oldOne_dualT`, `trace_newOne_dualT`: their values on the old
  basis and on the new density. `norm_dualT_le`: their norm for `1 ≤ ‖t‖`. `exists_corr_le`: the corrections
  are at most `X^(-10)`.
* `testT`: the test of the old labels on the patch, the family of the dual matrices on `I \ U` and of the
  trace at all other sites.

The coordinates of the corrected densities are in `GradedTransportCoords.lean`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth
namespace GradedTransport
open Transport ProductLaws LocalReplacement

/-! ### The dual matrices of the graded old basis -/

section OneSite
variable {q : ℕ} [NeZero q]

/-- The dual matrix of `P + t² (c - P + σ H_b)`, divided by the weight `ℓ`: the functional
`M ↦ ℓ⁻¹ ((1 - t⁻²) Tr(M) d_b(P) + t⁻² d_b(M))` with the coordinates `d_b` in the basis `c + σ H_b`. -/
def gradedDual (P c : Matrix (Fin q) (Fin q) ℂ) (σ ℓ : ℝ) (b : Fin q × Fin q) (t : ℂ) :
    Matrix (Fin q) (Fin q) ℂ :=
  (ℓ : ℂ)⁻¹ • (((1 - (t ^ 2)⁻¹) * coord c σ b P) • (1 : Matrix (Fin q) (Fin q) ℂ) + (t ^ 2)⁻¹ • dualMat c σ b)

variable {P c : Matrix (Fin q) (Fin q) ℂ} {σ ℓ : ℝ} {b : Fin q × Fin q} {t : ℂ}

theorem trace_gradedDual_mul (M : Matrix (Fin q) (Fin q) ℂ) : trace (gradedDual P c σ ℓ b t * M) =
    (ℓ : ℂ)⁻¹ * ((1 - (t ^ 2)⁻¹) * coord c σ b P * trace M + (t ^ 2)⁻¹ * coord c σ b M) := by
  rw [gradedDual, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul,
    Matrix.one_mul, Matrix.smul_mul, trace_smul, trace_dualMat_mul]
  simp only [smul_eq_mul]

theorem trace_mul_gradedDual (M : Matrix (Fin q) (Fin q) ℂ) : trace (M * gradedDual P c σ ℓ b t) =
    (ℓ : ℂ)⁻¹ * ((1 - (t ^ 2)⁻¹) * coord c σ b P * trace M + (t ^ 2)⁻¹ * coord c σ b M) := by
  rw [trace_mul_comm, trace_gradedDual_mul]

/-- The value on a matrix `P + t² (N - P)` with traces one is the coordinate of `N`. -/
theorem trace_mul_gradedDual_of_trace_one (hP : trace P = 1) {N : Matrix (Fin q) (Fin q) ℂ}
    (hN : trace N = 1) (ht : t ≠ 0) :
    trace ((P + t ^ 2 • (N - P)) * gradedDual P c σ ℓ b t) = (ℓ : ℂ)⁻¹ * coord c σ b N := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  rw [trace_mul_gradedDual, trace_add, trace_smul, trace_sub, hP, hN, sub_self, smul_zero, add_zero,
    map_add, map_smul, map_sub, smul_eq_mul]
  field_simp
  ring

/-- The dual matrices are self-adjoint for real `t`: the adjoint is the one at the conjugate parameter. -/
theorem conjTranspose_gradedDual (hP : P.IsHermitian) (hc : c.IsHermitian) :
    (gradedDual P c σ ℓ b (star t))ᴴ = gradedDual P c σ ℓ b t := by
  have h1 : star (coord c σ b P) = coord c σ b P := by rw [← coord_conjTranspose hc, hP.eq]
  have h2 : (dualMat c σ b)ᴴ = dualMat c σ b := by
    ext i j
    rw [conjTranspose_apply, dualMat, of_apply, of_apply, ← coord_conjTranspose hc, conjTranspose_single,
      star_one]
  rw [gradedDual, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h2,
    conjTranspose_one, gradedDual]
  simp only [star_mul', star_sub, star_inv₀, star_pow, star_one, h1, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]

theorem norm_dualMat_le (hc : ‖c‖ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (b : Fin q × Fin q) :
    ‖dualMat c σ b‖ ≤ q ^ 2 * ((9 * q + 10) / σ) := by
  rw [Matrix.matrix_eq_sum_single (dualMat c σ b)]
  refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_).trans_eq
    (b := ∑ _i : Fin q, ∑ _j : Fin q, (9 * (q : ℝ) + 10) / σ) ?_
  · have h : Matrix.single i j (dualMat c σ b i j) = dualMat c σ b i j • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h, norm_smul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le _ _)).trans ?_
    rw [dualMat, of_apply]
    exact (norm_coord_le hc hσ hσ1 b _).trans (mul_le_of_le_one_right (by positivity) (norm_single_le _ _))
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The dual matrices are bounded for `1 ≤ ‖t‖`. -/
theorem norm_gradedDual_le (hP : ‖P‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hℓ : 0 < ℓ)
    (ht : 1 ≤ ‖t‖) : ‖gradedDual P c σ ℓ b t‖ ≤ ℓ⁻¹ * ((q ^ 2 + 2) * ((9 * q + 10) / σ)) := by
  have hK : 0 ≤ (9 * (q : ℝ) + 10) / σ := by positivity
  have h1 : ‖(t ^ 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ht)
  have h2 : ‖1 - (t ^ 2)⁻¹‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have h3 : ‖coord c σ b P‖ ≤ (9 * q + 10) / σ :=
    (norm_coord_le hc hσ hσ1 b P).trans (mul_le_of_le_one_right hK hP)
  have h4 : ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤ 1 := norm_one_submatrix_le Function.injective_id
  rw [gradedDual, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_nonneg.mpr hℓ.le)
  rw [norm_smul, norm_smul, norm_mul]
  have h5 : ‖1 - (t ^ 2)⁻¹‖ * ‖coord c σ b P‖ * ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ ≤
      2 * ((9 * q + 10) / σ) := by
    refine (mul_le_of_le_one_right (by positivity) h4).trans ?_
    exact mul_le_mul h2 h3 (norm_nonneg _) (by norm_num)
  have h6 : ‖(t ^ 2)⁻¹‖ * ‖dualMat c σ b‖ ≤ q ^ 2 * ((9 * q + 10) / σ) :=
    (mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_dualMat_le hc hσ hσ1 b)
  linarith

end OneSite

section Site
variable {V : Type*} {q : ℕ} [NeZero q] {I : Finset V} {v : V → Fin q}
  {c₀ τ' : V → Matrix (Fin q) (Fin q) ℂ} {σ σ' : ℝ} {m : ℕ} {a₀ z : I → Fin q × Fin q} {t : ℂ}

/-- **The dual matrices of the graded old basis** at the site `x`, for the label `b`, divided by the
weight of `b`. -/
def dualT (m : ℕ) (v : V → Fin q) (c₀ : V → Matrix (Fin q) (Fin q) ℂ) (σ : ℝ) (a₀ : I → Fin q × Fin q)
    (x : I) (b : Fin q × Fin q) (t : ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  gradedDual (pureP v x) (c₀ x) σ (labelLaw q m (a₀ x) b) b t

theorem trace_pureP (v : V → Fin q) (x : V) : trace (pureP v x) = 1 := by
  rw [pureP, trace_single_eq_same]

theorem pureP_isHermitian (v : V → Fin q) (x : V) : (pureP v x).IsHermitian := by
  rw [IsHermitian, pureP, conjTranspose_single, star_one]

/-- **The dual matrices are dual to the graded old basis.** -/
theorem trace_oldOne_dualT {x : I} (hc : trace (c₀ x) = 1) (hσ : σ ≠ 0) (ht : t ≠ 0)
    (b b' : Fin q × Fin q) : trace (oldOne v c₀ σ x b' t * dualT m v c₀ σ a₀ x b t) =
      if b' = b then ((labelLaw q m (a₀ x) b : ℝ) : ℂ)⁻¹ else 0 := by
  have h1 : trace (c₀ x + (σ : ℂ) • simplex b') = 1 := by
    rw [trace_add, trace_smul, trace_simplex, hc, smul_zero, add_zero]
  rw [oldOne, sub_add_eq_add_sub, dualT, trace_mul_gradedDual_of_trace_one (trace_pureP v x) h1 ht,
    coord_input hc hσ]
  by_cases h : b' = b
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- The coordinates of the new centers are the weights of the labels. -/
theorem coord_nextCenter {c : I → Matrix (Fin q) (Fin q) ℂ} {x : I} (hc : trace (c x) = 1) (hσ : σ ≠ 0)
    (b : Fin q × Fin q) : coord (c x) σ b (nextCenter m c σ a₀ x) = labelLaw q m (a₀ x) b := by
  rw [nextCenter, map_sum]
  simp only [map_smul, coord_input hc hσ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, if_pos (mem_univ b)]

theorem trace_nextCenter {c : I → Matrix (Fin q) (Fin q) ℂ} {x : I} (hc : trace (c x) = 1) :
    trace (nextCenter m c σ a₀ x) = 1 := by
  rw [nextCenter, trace_sum]
  simp only [trace_smul, trace_add, trace_simplex, hc, smul_eq_mul, mul_zero, add_zero, mul_one]
  exact_mod_cast sum_labelLaw (m := m) (a₀ x)

/-- **The value of the dual matrices on the graded new density** is `1 + t corr`, with the corrections of
`LocalReplacement`. -/
theorem trace_newOne_dualT {x : I} (hc : trace (c₀ x) = 1) (hσ : σ ≠ 0) (ht : t ≠ 0)
    (hτ' : τ' x = nextCenter m (fun y : I => c₀ y) σ a₀ x) (b : Fin q × Fin q) :
    trace (newOne v τ' σ' x (z x) t * dualT m v c₀ σ a₀ x b t) =
      1 + t * corr m (fun y : I => c₀ y) σ σ' a₀ z x b := by
  have hl : ((labelLaw q m (a₀ x) b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (labelLaw_pos _ _).ne'
  have h1 : trace (τ' x) = 1 := by rw [hτ']; exact trace_nextCenter hc
  have h2 : coord (c₀ x) σ b (τ' x) = labelLaw q m (a₀ x) b := by
    rw [hτ']; exact coord_nextCenter (c := fun y : I => c₀ y) hc hσ b
  rw [newOne, Matrix.add_mul, trace_add, dualT,
    trace_mul_gradedDual_of_trace_one (trace_pureP v x) h1 ht, h2, inv_mul_cancel₀ hl, trace_mul_gradedDual,
    trace_smul, trace_simplex, smul_zero, mul_zero, zero_add, map_smul, smul_eq_mul, corr]
  field_simp

/-- The corrections are real. -/
theorem star_corr {c : I → Matrix (Fin q) (Fin q) ℂ} {x : I} (hc : (c x).IsHermitian) (b : Fin q × Fin q) :
    star (corr m c σ σ' a₀ z x b) = corr m c σ σ' a₀ z x b := by
  have h : star (coord (c x) σ b (simplex (z x))) = coord (c x) σ b (simplex (z x)) := by
    rw [← coord_conjTranspose hc, (simplex_isHermitian _).eq]
  simp only [corr, star_div₀, star_mul', h, Complex.star_def, Complex.conj_ofReal]

theorem inv_pow_le_labelLaw (a b : Fin q × Fin q) : ((q : ℝ) ^ (m + 2))⁻¹ ≤ labelLaw q m a b := by
  refine le_trans (le_of_eq ?_) (le_labelLaw (q := q) (m := m) a b)
  rw [pow_add, mul_inv, div_eq_mul_inv]

theorem inv_labelLaw_le (a b : Fin q × Fin q) : (labelLaw q m a b)⁻¹ ≤ (q : ℝ) ^ (m + 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [inv_le_comm₀ (labelLaw_pos a b) (by positivity)]
  exact inv_pow_le_labelLaw a b

/-- The size of the corrections. -/
theorem norm_corr_le {c : I → Matrix (Fin q) (Fin q) ℂ} {x : I} (hc : ‖c x‖ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hσ' : 0 ≤ σ') (b : Fin q × Fin q) :
    ‖corr m c σ σ' a₀ z x b‖ ≤ σ' * ((9 * q + 10) / σ) * (q : ℝ) ^ (m + 2) := by
  have h1 : ‖coord (c x) σ b (simplex (z x))‖ ≤ (9 * q + 10) / σ :=
    (norm_coord_le hc hσ hσ1 b _).trans (mul_le_of_le_one_right (by positivity) (norm_simplex_le _))
  have hl := labelLaw_pos (q := q) (m := m) (a₀ x) b
  rw [corr, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hσ',
    Real.norm_of_nonneg hl.le, div_eq_mul_inv]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hσ') (inv_labelLaw_le _ _) (inv_nonneg.mpr hl.le)
    (by positivity)

/-- The norm of the dual matrices for `1 ≤ ‖t‖`. -/
theorem norm_dualT_le {x : I} (hc : ‖c₀ x‖ ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (ht : 1 ≤ ‖t‖)
    (b : Fin q × Fin q) : ‖dualT m v c₀ σ a₀ x b t‖ ≤
      (q : ℝ) ^ (m + 2) * ((q ^ 2 + 2) * ((9 * q + 10) / σ)) := by
  have hP : ‖pureP v x‖ ≤ 1 := norm_single_le _ _
  refine (norm_gradedDual_le hP hc hσ hσ1 (labelLaw_pos _ _) ht).trans ?_
  exact mul_le_mul_of_nonneg_right (inv_labelLaw_le _ _) (by positivity)

/-- **The corrections are at most `X^(-10)`** under the hypotheses on the spreads and on `m`. -/
theorem exists_corr_le (q : ℕ) [NeZero q] : ∃ X₀ : ℕ, ∀ {V : Type*} {I : Finset V} {X m : ℕ} {σ σ' : ℝ}
    {c : I → Matrix (Fin q) (Fin q) ℂ} {a₀ z : I → Fin q × Fin q} {x : I}, X₀ ≤ X → ‖c x‖ ≤ 1 → 0 < σ →
    σ ≤ 1 → 0 ≤ σ' → σ' ≤ (X : ℝ) ^ (-20 : ℝ) * σ → (q : ℝ) ^ m ≤ (X : ℝ) ^ 5 →
    ∀ b, ‖corr m c σ σ' a₀ z x b‖ ≤ (X : ℝ) ^ (-10 : ℝ) := by
  refine ⟨max 1 ((9 * q + 10) * q ^ 2), ?_⟩
  intro V I X m σ σ' c a₀ z x hX hc hσ hσ1 hσ' hσσ' hm b
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (le_max_left _ _).trans hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hXq : (9 * (q : ℝ) + 10) * q ^ 2 ≤ X := by exact_mod_cast (le_max_right _ _).trans hX
  refine (norm_corr_le hc hσ hσ1 hσ' b).trans ?_
  have h1 : σ' * ((9 * q + 10) / σ) ≤ (X : ℝ) ^ (-20 : ℝ) * (9 * q + 10) := by
    refine (mul_le_mul_of_nonneg_right hσσ' (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h2 : (X : ℝ) ^ (-20 : ℝ) = ((X : ℝ) ^ 20)⁻¹ := by
    rw [Real.rpow_neg hX0.le]; norm_cast
  have h3 : (X : ℝ) ^ (-10 : ℝ) = ((X : ℝ) ^ 10)⁻¹ := by
    rw [Real.rpow_neg hX0.le]; norm_cast
  calc σ' * ((9 * q + 10) / σ) * (q : ℝ) ^ (m + 2) ≤
        (X : ℝ) ^ (-20 : ℝ) * (9 * q + 10) * ((X : ℝ) ^ 5 * q ^ 2) := by
        rw [pow_add]
        have h4 : (0 : ℝ) ≤ (X : ℝ) ^ (-20 : ℝ) := Real.rpow_nonneg hX0.le _
        gcongr
    _ = ((9 * q + 10) * q ^ 2) * ((X : ℝ) ^ 5 * ((X : ℝ) ^ 20)⁻¹) := by rw [h2]; ring
    _ ≤ X * ((X : ℝ) ^ 5 * ((X : ℝ) ^ 20)⁻¹) := mul_le_mul_of_nonneg_right hXq (by positivity)
    _ = ((X : ℝ) ^ 14)⁻¹ := by field_simp
    _ ≤ (X : ℝ) ^ (-10 : ℝ) := by
        rw [h3]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hX1 (by norm_num))

/-! ### The tests of the old labels on the patch -/

/-- **The test of the old labels `w`** on the patch: the graded dual matrices on `I \ U`, and the trace at
the storage sites and off `I`. -/
def testT [DecidableEq V] (U I : Finset V) (m : ℕ) (v : V → Fin q) (c₀ : V → Matrix (Fin q) (Fin q) ℂ)
    (σ : ℝ) (a₀ w : I → Fin q × Fin q) (t : ℂ) (x : V) : Matrix (Fin q) (Fin q) ℂ :=
  if h : x ∈ I ∧ x ∉ U then dualT m v c₀ σ a₀ ⟨x, h.1⟩ (w ⟨x, h.1⟩) t else 1

variable [DecidableEq V] {U : Finset V} {w : I → Fin q × Fin q}

theorem testT_of_mem {x : V} (h : x ∈ I) (h' : x ∉ U) :
    testT U I m v c₀ σ a₀ w t x = dualT m v c₀ σ a₀ ⟨x, h⟩ (w ⟨x, h⟩) t := dif_pos ⟨h, h'⟩

theorem testT_of_storage {x : V} (h : x ∈ U) : testT U I m v c₀ σ a₀ w t x = 1 := dif_neg fun h' => h'.2 h

theorem testT_of_notMem {x : V} (h : x ∉ I) : testT U I m v c₀ σ a₀ w t x = 1 := dif_neg fun h' => h h'.1

/-- The adjoint of a test is the test at the conjugate parameter. -/
theorem conjTranspose_testT (hc : ∀ x ∈ I, (c₀ x).IsHermitian) (x : V) :
    (testT U I m v c₀ σ a₀ w (star t) x)ᴴ = testT U I m v c₀ σ a₀ w t x := by
  by_cases h : x ∈ I ∧ x ∉ U
  · rw [testT_of_mem h.1 h.2, testT_of_mem h.1 h.2, dualT,
      conjTranspose_gradedDual (pureP_isHermitian v x) (hc x h.1), dualT]
  · rw [testT, testT, dif_neg h, dif_neg h, conjTranspose_one]

end Site

end GradedTransport
end GibbsDepth
