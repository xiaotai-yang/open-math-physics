import Gibbs.Rows.Cauchy

/-! # Gaussian bounds compatible with both sampler weights -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

def bell (x : ℝ) := exp (-(1/8)*x^2)
def mass := ∫ x, bell x
def gainU := base^2 * exp 1
def gainT := (√(π/2))⁻¹ ^ 2 * exp (π^2/2)

lemma bell_pos (x : ℝ) : 0 < bell x := exp_pos _
lemma bell_small (x : ℝ) : bell x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg x))
lemma bell_int : Integrable bell := integrable_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ)/8)
lemma mass_pos : 0 < mass := by
  unfold mass bell
  rw [integral_gaussian]
  positivity

lemma gainU_pos : 0 < gainU := by have p := base_pos; unfold gainU; positivity
lemma gainT_pos : 0 < gainT := by unfold gainT; positivity

lemma accept_square (u : ℝ) : accept u^2 = exp (-max (u+1/2) 0) := by
  rw [accept,sq,←exp_add,add_halves]

lemma accept_shift (u v : ℝ) :
    max (v+1/2) 0 - max (u+1/2) 0 ≤ |v-u| := by
  have p := le_abs_self (v-u)
  have c := abs_nonneg (v-u)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (u+1/2) 0]) (by linarith [le_max_right (u+1/2) 0])

lemma freq_weight (u v : ℝ) :
    accept u^2 * bare v u^2 ≤ gainU * bell (v-u)^2 * accept v^2 := by
  rw [accept_square,accept_square,bare_eq,mul_pow,bell,gainU,sq (exp _),sq (exp _),
    mul_left_comm (exp _) (base^2),mul_assoc (base^2),mul_assoc (base^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp only [←exp_add]
  apply exp_le_exp.mpr
  have h := sq_nonneg (|v-u|-2)
  rw [sub_sq,sq_abs] at h
  linarith [accept_shift u v]

lemma time_weight (s t : ℝ) :
    CKG.density s^2 ≤ gainT * exp (2*π*|t|) * bell s * density (t+s) := by
  have a : CKG.density s^2 ≤ gainT * exp (2*π*|t|) * bell s * exp (-(2*π*|t+s|)) := by
    rw [CKG.density,mul_pow,sq (exp _),gainT,bell]
    simp only [mul_assoc,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply exp_le_exp.mpr
    have h := sq_nonneg (2*|s|-π)
    rw [sub_sq,mul_pow,sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left (abs_add_le t s) pi_pos.le, sq_nonneg s]
  apply a.trans
  have u := gainT_pos
  have v := bell_pos s
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rw [mul_comm]
  exact density_lower _

end Rows
end Gibbs
