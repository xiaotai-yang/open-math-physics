import GibbsDepth.GramMatch

/-!
# Lemma 1: weights after the remaining corrections

* `transformed_ensemble`: Eq. (15), the exact ensemble of `T A T† / Tr(T A T†)`.
* `normalize_replace`: Eq. (16), replacing `T` by `T'` in the vectors costs at most `2δ`.
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The unit vector in the direction of `v` (zero if `v = 0`). -/
def normalize (v : n → ℂ) : n → ℂ := ((vnorm v)⁻¹ : ℂ) • v

theorem vnorm_normalize {v : n → ℂ} (h : v ≠ 0) : vnorm (normalize v) = 1 := by
  have h0 : vnorm v ≠ 0 := fun e => h (vnorm_eq_zero.mp e)
  rw [normalize, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg v),
    inv_mul_cancel₀ h0]

theorem ket_normalize (v : n → ℂ) : ((vnorm v ^ 2 : ℝ) : ℂ) • ket (normalize v) = ket v := by
  by_cases h : v = 0
  · subst h; simp [normalize, ket]
  · have h0 : vnorm v ≠ 0 := fun e => h (vnorm_eq_zero.mp e)
    rw [normalize, ket_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (vnorm_nonneg v),
      smul_smul, ← Complex.ofReal_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 h0),
      Complex.ofReal_one, one_smul]

/-- Two nonzero vectors that are close have close directions. For `‖x‖ ≥ 1/2` the constant is `4`,
as used after Eq. (37). -/
theorem normalize_sub_le {x : n → ℂ} (hx : x ≠ 0) (y : n → ℂ) :
    vnorm (normalize x - normalize y) ≤ 2 * vnorm (x - y) / vnorm x := by
  have h0 : 0 < vnorm x := (vnorm_nonneg x).lt_of_ne fun e => hx (vnorm_eq_zero.mp e.symm)
  have hy1 : vnorm (normalize y) ≤ 1 := by
    by_cases h : y = 0
    · subst h; simp [normalize, vnorm_zero]
    · exact (vnorm_normalize h).le
  have e : normalize x - normalize y = ((vnorm x)⁻¹ : ℂ) • ((x - y) +
      ((vnorm y - vnorm x : ℝ) : ℂ) • normalize y) := by
    by_cases h : y = 0
    · subst h; simp [normalize]
    · have hy : (vnorm y : ℂ) ≠ 0 := by exact_mod_cast fun e => h (vnorm_eq_zero.mp e)
      have hx' : (vnorm x : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      funext i
      simp only [normalize, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
  rw [e, vnorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h0.le)
  refine (vnorm_add_le _ _).trans ?_
  rw [vnorm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_vnorm_sub_vnorm_le y x
  rw [vnorm_sub_comm] at h1
  have := mul_le_mul h1 hy1 (vnorm_nonneg _) (vnorm_nonneg _)
  linarith

/-- **Lemma 1, second part.** If `‖T' T⁻¹ - 1‖ ≤ δ` then replacing `T` by `T'` in a branch vector
moves its direction by at most `2δ`. -/
theorem normalize_replace {T Tinv T' : Matrix n n ℂ} (hT : Tinv * T = 1) {δ : ℝ}
    (hδ : ‖T' * Tinv - 1‖ ≤ δ) (ψ : n → ℂ) (hψ : T *ᵥ ψ ≠ 0) :
    vnorm (normalize (T *ᵥ ψ) - normalize (T' *ᵥ ψ)) ≤ 2 * δ := by
  refine (normalize_sub_le hψ _).trans ?_
  have h0 : 0 < vnorm (T *ᵥ ψ) :=
    (vnorm_nonneg _).lt_of_ne fun e => hψ (vnorm_eq_zero.mp e.symm)
  rw [div_le_iff₀ h0, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have e : T *ᵥ ψ - T' *ᵥ ψ = -((T' * Tinv - 1) *ᵥ (T *ᵥ ψ)) := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec, Matrix.mul_assoc, hT, Matrix.mul_one]
    abel
  rw [e, vnorm_neg]
  exact (vnorm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hδ (vnorm_nonneg _))

variable {ι : Type*} [Fintype ι]

/-- **Lemma 1, first part.** For a nonzero positive sum `A = ∑ c_z |ψ_z⟩⟨ψ_z|` and an invertible `T`,
Eq. (15) is an exact ensemble of the normalized matrix `T A T† / Tr(T A T†)`: the weights
`c_z ‖T ψ_z‖² / ∑_w c_w ‖T ψ_w‖²` are probabilities and the vectors are the normalized `T ψ_z`. -/
theorem transformed_ensemble {T Tinv : Matrix n n ℂ} (hT : Tinv * T = 1) {c : ι → ℝ}
    (hc : ∀ z, 0 ≤ c z) (ψ : ι → n → ℂ) (hA : ∑ z, (c z : ℂ) • ket (ψ z) ≠ 0) :
    let N := ∑ w, c w * vnorm (T *ᵥ ψ w) ^ 2
    let ρ := (trace (T * (∑ z, (c z : ℂ) • ket (ψ z)) * Tᴴ))⁻¹ •
      (T * (∑ z, (c z : ℂ) • ket (ψ z)) * Tᴴ)
    0 < N ∧ (∀ z, 0 ≤ c z * vnorm (T *ᵥ ψ z) ^ 2 / N) ∧
      ∑ z, c z * vnorm (T *ᵥ ψ z) ^ 2 / N = 1 ∧
      ρ = ∑ z, ((c z * vnorm (T *ᵥ ψ z) ^ 2 / N : ℝ) : ℂ) • ket (normalize (T *ᵥ ψ z)) := by
  intro N ρ
  have hterm : ∀ z, 0 ≤ c z * vnorm (T *ᵥ ψ z) ^ 2 := fun z => mul_nonneg (hc z) (sq_nonneg _)
  have hN : 0 < N := by
    refine (sum_nonneg fun z _ => hterm z).lt_of_ne fun h0 => hA ?_
    refine sum_eq_zero fun z _ => ?_
    have hz := (sum_eq_zero_iff_of_nonneg fun z _ => hterm z).mp h0.symm z (mem_univ z)
    rcases mul_eq_zero.mp hz with h | h
    · rw [h]; simp
    · have h1 : T *ᵥ ψ z = 0 := vnorm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
      have h2 : ψ z = 0 := by
        have := congrArg (Tinv *ᵥ ·) h1
        simpa [mulVec_mulVec, hT] using this
      rw [h2]; simp [ket]
  have hconj : T * (∑ z, (c z : ℂ) • ket (ψ z)) * Tᴴ = ∑ z, (c z : ℂ) • ket (T *ᵥ ψ z) := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_ket_mul]
  have htr : trace (T * (∑ z, (c z : ℂ) • ket (ψ z)) * Tᴴ) = (N : ℂ) := by
    rw [hconj, trace_sum]
    simp only [trace_smul, trace_ket, smul_eq_mul, N]
    push_cast
    rfl
  refine ⟨hN, fun z => div_nonneg (hterm z) hN.le, ?_, ?_⟩
  · rw [← sum_div, div_self hN.ne']
  · change (trace (T * (∑ z, (c z : ℂ) • ket (ψ z)) * Tᴴ))⁻¹ • _ = _
    rw [htr, hconj, smul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← ket_normalize (T *ᵥ ψ z), smul_smul, smul_smul]
    congr 1
    push_cast
    ring

end GibbsDepth
