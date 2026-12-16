import Gibbs.Fourier.Logistic
import Gibbs.Fourier.Signal

/-!
# Transferring a finite-speed estimate through the logarithm kernel
-/
noncomputable section
open Real Set MeasureTheory
namespace Gibbs
open CKG

lemma log_envelope {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) :
    exp (|logistic x| / 2) ≤ 2*π * envelope x := by
  have u : 1 ≤ 2*π * CKG.weight x := by
    have i := Real.log_nonpos h.1.le h.2.le
    have j := Real.log_nonpos (sub_nonneg.mpr h.2.le) (sub_le_self 1 h.1.le)
    rw [CKG.weight,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact one_le_exp (by linarith)
  rw [logistic, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2),mul_div_cancel_left₀ _ two_ne_zero]
  refine (le_mul_of_one_le_left (exp_nonneg _) u).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (envelope_bound x) (by positivity)

lemma time_split {v s t A B q : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (a : q ≤ A * exp (-(1/2)*s) * exp (v*|t|)) (b : q ≤ B) :
    q ≤ (A+B) * exp (-(Modes.reduced v)*s) * exp (|t|/2) := by
  have e : (1+v) * Modes.reduced v = 1/4 := mul_div_cancel₀ _ (by positivity)
  rw [mul_assoc,← exp_add]
  rcases le_total (Modes.reduced v * s) (|t|/2) with u|u
  · have m : 1 ≤ exp (-(Modes.reduced v)*s + |t|/2) := one_le_exp (by linarith)
    exact b.trans ((le_add_of_nonneg_left ha).trans
      (le_mul_of_one_le_right (by positivity) m))
  · refine a.trans ?_
    rw [mul_assoc,← exp_add]
    apply mul_le_mul (le_add_of_nonneg_right hb) _ (exp_nonneg _) (by positivity)
    rw [exp_le_exp]
    linarith [congrArg (fun z : ℝ => z*s) e, mul_le_mul_of_nonneg_left u hv,
      mul_nonneg (Modes.reduced_pos hv).le hs, abs_nonneg t]

def logCost := (2*π)*(∫ x, envelope x ∂onUnit)

lemma logCost_nonneg : 0 ≤ logCost :=
  mul_nonneg (by positivity) (integral_nonneg envelope_nonneg)

theorem integral_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v s A B : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {f : ℝ → E}
    (a : ∀ x, ‖f x‖ ≤ A * exp (-(1/2)*s) * exp (v*|logistic x|))
    (b : ∀ x, ‖f x‖ ≤ B) :
    ‖∫ x, f x ∂onUnit‖ ≤ logCost * (A+B) * exp (-(Modes.reduced v)*s) := by
  let C := (A+B) * exp (-(Modes.reduced v)*s)
  have h : ∀ᵐ x ∂onUnit, ‖f x‖ ≤ C * (2*π * envelope x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
      with x hx
    exact (time_split hv hs ha hb (a x) (b x)).trans
      (mul_le_mul_of_nonneg_left (log_envelope hx) (by positivity))
  refine (norm_integral_le_of_norm_le ((envelope_finite.const_mul _).const_mul _) h).trans ?_
  rw [integral_const_mul,integral_const_mul]
  unfold C logCost
  exact le_of_eq (by ring)

end Gibbs
