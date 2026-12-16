import Gibbs.Endpoint.Positive

/-! # Map the open disk to the strip -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

def upper (z : ℂ) := I * ((1+z)/(1-z))

def strip (z : ℂ) := Complex.log (upper z)/I/(π:ℂ)

lemma away (h : z ∈ Metric.ball (0:ℂ) 1) : 1-z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  simp [←e] at h

lemma upper_im (h : z ∈ Metric.ball (0:ℂ) 1) : 0 < (upper z).im := by
  have v : ‖z‖ < 1 := by simpa using h
  have u := Complex.sq_norm_sub_sq_re z
  have m := Complex.normSq_pos.mpr (away h)
  rw [upper,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,zero_add,one_mul,
    Complex.div_re,←add_div]
  apply div_pos _ m
  simp only [Complex.add_re,Complex.one_re,Complex.sub_re,Complex.add_im,
    Complex.sub_im,Complex.one_im]
  nlinarith [norm_nonneg z]

lemma strip_zero : strip 0 = 1/2 := by
  have k : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  rw [strip,upper,add_zero,sub_zero,div_one,mul_one,Complex.log_I,
    mul_div_cancel_right₀ _ Complex.I_ne_zero]
  field_simp

lemma range_strip (h : z ∈ Metric.ball (0:ℂ) 1) : 0 ≤ (strip z).re ∧ (strip z).re ≤ 1 := by
  have k : (strip z).re = (upper z).arg/π := by
    rw [strip,Complex.div_ofReal_re,Complex.div_I,Complex.neg_re,
      Complex.mul_I_re,neg_neg,Complex.log_im]
  rw [k]
  exact ⟨div_nonneg (Complex.arg_nonneg_iff.mpr (upper_im h).le) pi_pos.le,
    (div_le_one pi_pos).mpr (Complex.arg_le_pi _)⟩

lemma analytic_strip (h : z ∈ Metric.ball (0:ℂ) 1) : DifferentiableAt ℂ strip z := by
  have e : upper z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (upper_im h).ne')
  have g : DifferentiableAt ℂ upper z := by
    have k := away h
    unfold upper
    fun_prop (disch := assumption)
  exact (((Complex.differentiableAt_log e).comp z g).div_const I).div_const _

end Gibbs.Endpoint
