import Gibbs.Rows.Clock

/-! # Matched normalization for real time and beta measures -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

open Set

def density (t : ℝ) := 2/(exp (2*π*t)+exp (-(2*π*t)))

lemma density_pos (t : ℝ) : 0 < density t := by unfold density; positivity

lemma density_lower (t : ℝ) : 1 ≤ exp (2*π*|t|) * density t := by
  rw [density,←mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_two]
  apply add_le_add
  · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  rw [←mul_neg]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity))

lemma weight_change (p : x ∈ Ioo (0:ℝ) 1) : jac x * density (clock x) = CKG.weight x := by
  let a := log x + log (1-x)
  have g : x*(1-x) = exp a := by
    unfold a
    rw [exp_add,exp_log p.1,exp_log (sub_pos.mpr p.2)]
  have k : 2*π*clock x = (log x-log (1-x))/2 := by
    rw [clock]
    field_simp
    ring
  have f : exp (a/2) * (exp (2*π*clock x)+exp (-(2*π*clock x))) = 1 := by
    rw [k,mul_add,←exp_add,←exp_add,show a/2+(log x-log (1-x))/2 = log x by unfold a;ring,
      show a/2+ -((log x-log (1-x))/2) = log (1-x) by unfold a;ring,
      exp_log p.1,exp_log (sub_pos.mpr p.2)]
    ring
  have e : density (clock x) = 2*exp (a/2) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [mul_assoc,f,mul_one]
  rw [e,jac,mul_assoc (4*π),g,CKG.weight]
  change (4*π*exp a)⁻¹ * (2*exp (a/2)) = (2*π)⁻¹ * exp (-a/2)
  rw [show exp a = exp (a/2)*exp (a/2) by rw [←exp_add,add_halves],
    neg_div,exp_neg]
  field_simp
  ring

lemma change_tilt (u : ℝ) (p : x ∈ Ioo (0:ℝ) 1) :
    |jac x| • ((density (clock x):ℂ) * phase u (clock x)) = tilt 0 u x := by
  rw [abs_of_pos (jac_pos p),Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,
    weight_change p,tilt,zero_mul,exp_zero,Complex.ofReal_one,one_mul]

end Rows
end Gibbs
