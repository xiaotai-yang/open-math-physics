import GibbsDepth.Weights

/-!
# Section 4.1: one angle for a deterministic update

`phase P z = 1 + (z - 1) P` multiplies the range of a projection `P` by `z` and fixes its kernel.
`one_angle` is Eq. (36) and `one_angle_circuit` is Eq. (37).
-/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace GibbsDepth

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An orthogonal projection. -/
structure IsProj (P : Matrix n n ℂ) : Prop where
  sq : P * P = P
  adj : Pᴴ = P

/-- The gate `R_P(z)` of Eq. (35). -/
def phase (P : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ := 1 + (z - 1) • P

theorem phase_mem_unitary {P : Matrix n n ℂ} (hP : IsProj P) {z : ℂ} (hz : ‖z‖ = 1) :
    phase P z ∈ unitary (Matrix n n ℂ) := by
  have hzz : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hz]; simp
  have key : ∀ w : ℂ, star w * w = 1 → (phase P w)ᴴ * phase P w = 1 := by
    intro w hw
    have e : star (w - 1) + (w - 1) + star (w - 1) * (w - 1) = 0 := by
      rw [star_sub, star_one]; linear_combination hw
    calc (phase P w)ᴴ * phase P w
        = 1 + (star (w - 1) + (w - 1) + star (w - 1) * (w - 1)) • P := by
          rw [phase, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hP.adj]
          generalize star (w - 1) = t'
          generalize w - 1 = t
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, smul_mul_smul_comm, hP.sq, add_smul, add_smul]
          abel
      _ = 1 := by rw [e, zero_smul, add_zero]
  exact Unitary.mem_iff.mpr ⟨key z hzz, mul_eq_one_comm.mp (key z hzz)⟩

theorem ket_isProj {v : n → ℂ} (hv : vnorm v = 1) : IsProj (ket v) where
  sq := by
    rw [ket, vecMulVec_mul_vecMulVec, star_dotProduct_self, hv]
    simp
  adj := (ket_posSemidef v).1.eq

theorem ket_mulVec (v w : n → ℂ) : ket v *ᵥ w = (star v ⬝ᵥ w) • v := by
  rw [ket, vecMulVec_mulVec]
  funext i
  simp [mul_comm]

/-- Such a point on the unit circle exists since `1/c ≤ 2`. -/
theorem exists_angle {c : ℝ} (hc : 1 / 2 ≤ c) : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z - 1‖ = 1 / c := by
  have hc0 : 0 < c := by linarith
  set x : ℝ := 1 - 1 / (2 * c ^ 2) with hx
  have h1 : 1 / (2 * c ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 0 < 1 / (2 * c ^ 2) := by positivity
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  refine ⟨⟨x, √(1 - x ^ 2)⟩, ?_, ?_⟩
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, Real.mul_self_sqrt hx2]
    ring
  · have hpos : 0 ≤ 1 / c := by positivity
    refine (pow_left_inj₀ (norm_nonneg _) hpos two_ne_zero).mp ?_
    rw [← Complex.normSq_eq_norm_sq]
    have : ((⟨x, √(1 - x ^ 2)⟩ : ℂ) - 1) = ⟨x - 1, √(1 - x ^ 2)⟩ := by
      apply Complex.ext <;> simp
    rw [this, Complex.normSq_mk, Real.mul_self_sqrt hx2, hx]
    field_simp
    ring

/-- **Eq. (36).** Apply one phase on the selected subspace and then the same phase on the line of
`v`. If `|z| = 1` and `|z - 1| = 1/‖P v‖` the rejected component cancels. -/
theorem one_angle {P : Matrix n n ℂ} (hP : IsProj P) {v : n → ℂ} (hv : vnorm v = 1) {z : ℂ}
    (hz : ‖z‖ = 1) (hP0 : P *ᵥ v ≠ 0) (hz1 : ‖z - 1‖ = 1 / vnorm (P *ᵥ v)) :
    phase (ket v) z *ᵥ (phase P z *ᵥ v) = (z - 1) • (P *ᵥ v) := by
  have hc : vnorm (P *ᵥ v) ≠ 0 := fun e => hP0 (vnorm_eq_zero.mp e)
  have hPv : star v ⬝ᵥ (P *ᵥ v) = ((vnorm (P *ᵥ v) ^ 2 : ℝ) : ℂ) := by
    rw [vnorm_mulVec_sq, hP.adj, hP.sq]
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hz]; simp
  have hsq : (z - 1) ^ 2 * ((vnorm (P *ᵥ v) ^ 2 : ℝ) : ℂ) = -z := by
    have h1 : (z - 1) * star (z - 1) = ((‖z - 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    have h2 : ((‖z - 1‖ ^ 2 : ℝ) : ℂ) * ((vnorm (P *ᵥ v) ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hz1, one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hc),
        Complex.ofReal_one]
    have h3 : (z - 1) ^ 2 = -z * ((z - 1) * star (z - 1)) := by
      rw [star_sub, star_one]; linear_combination (z - 1) * hzz
    rw [h3, h1, mul_assoc, h2, mul_one]
  have e1 : phase P z *ᵥ v = v + (z - 1) • (P *ᵥ v) := by
    rw [phase, add_mulVec, one_mulVec, smul_mulVec]
  have e2 : star v ⬝ᵥ (v + (z - 1) • (P *ᵥ v)) =
      1 + (z - 1) * ((vnorm (P *ᵥ v) ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_add, dotProduct_smul, hPv, star_dotProduct_self, hv]; simp
  rw [e1, phase, add_mulVec, one_mulVec, smul_mulVec, ket_mulVec, e2, smul_smul]
  have e3 : (z - 1) * (1 + (z - 1) * ((vnorm (P *ᵥ v) ^ 2 : ℝ) : ℂ)) = -1 := by
    linear_combination hsq
  rw [e3]
  funext i
  simp

/-- **Eq. (37).** With one use of `W`, `W†`, `W` and two phases, the unit vector `ψ` is sent to a unit
multiple of the normalized selected component `P W ψ`. -/
theorem one_angle_circuit {W P : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) (hP : IsProj P)
    {ψ : n → ℂ} (hψ : vnorm ψ = 1) {z : ℂ} (hz : ‖z‖ = 1) (h0 : P *ᵥ (W *ᵥ ψ) ≠ 0)
    (hz1 : ‖z - 1‖ = 1 / vnorm (P *ᵥ (W *ᵥ ψ))) :
    (W * phase (ket ψ) z * Wᴴ * phase P z * W) *ᵥ ψ = (z - 1) • (P *ᵥ (W *ᵥ ψ)) := by
  have hWW : W * Wᴴ = 1 := hW.2
  have e : W * phase (ket ψ) z * Wᴴ = phase (ket (W *ᵥ ψ)) z := by
    rw [phase, phase, ← mul_ket_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hWW]
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec]
  exact one_angle hP (by rw [vnorm_unitary_mulVec hW, hψ]) hz h0 hz1

end GibbsDepth
