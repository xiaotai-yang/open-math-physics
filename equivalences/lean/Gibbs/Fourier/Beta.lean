import Gibbs.Fourier.Loss
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The hyperbolic secant multiplier from Euler's beta integral

Using x in (0,1) as the time coordinate avoids a contour shift. The strip
of convergence of the same beta integral supplies an exponential moment.
-/
noncomputable section
open Real MeasureTheory Set
namespace Gibbs.CKG

def clock (x : ℝ) := (log x - log (1-x)) / (4*π)
def weight (x : ℝ) := (2*π)⁻¹ * exp (-(log x + log (1-x))/2)
def coord (a b : ℝ) : ℂ := 1/2 + ((a:ℂ) + b * Complex.I) / ↑(4*π)
def betaTerm (z : ℂ) (x : ℝ) := (x:ℂ) ^ (z-1) * (1-(x:ℂ)) ^ ((1-z)-1)
def tilt (a b x : ℝ) : ℂ :=
  (weight x : ℂ) * ((exp (a * clock x) : ℂ) * phase b (clock x))

lemma weight_pos (x : ℝ) : 0 < weight x := by unfold weight; positivity

lemma coord_re (a b : ℝ) : (coord a b).re = 1/2 + a/(4*π) := by
  rw [coord, Complex.add_re, Complex.div_ofReal_re]
  simp

lemma beta_strip {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) :
    0 < (coord a b).re ∧ 0 < (1 - coord a b).re := by
  rw [Complex.sub_re, Complex.one_re, coord_re]
  obtain ⟨p,q⟩ := abs_le.mp ha
  have z : (0:ℝ) < 4 * π := by positivity
  have u : -1/2 < a/(4*π) := (lt_div_iff₀ z).mpr (by linarith [two_le_pi])
  have v : a/(4*π) < 1/2 := (div_lt_iff₀ z).mpr (by linarith [two_le_pi])
  constructor <;> linarith

lemma beta_phase (a b x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    tilt a b x = ((2*π : ℝ) : ℂ)⁻¹ * betaTerm (coord a b) x := by
  have p := hx.1
  have q := sub_pos.mpr hx.2
  rw [tilt, weight, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc, betaTerm,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_one,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr p.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr q.ne'),
    ← Complex.ofReal_log p.le, ← Complex.ofReal_log q.le, phase, Complex.ofReal_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  unfold clock coord
  push_cast
  ring

lemma tilt_integrable {a : ℝ} (ha : |a| ≤ 1) (b : ℝ) :
    IntegrableOn (tilt a b) (Ioo (0:ℝ) 1) := by
  obtain ⟨p,q⟩ := beta_strip ha b
  have h : IntegrableOn (betaTerm (coord a b)) (Ioo (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent p q)
  exact IntegrableOn.congr_fun (h.const_mul ((2*π : ℝ) : ℂ)⁻¹)
    (fun x hx => (beta_phase a b x hx).symm) measurableSet_Ioo

lemma beta_eval (b : ℝ) :
    Complex.betaIntegral (coord 0 b) (1 - coord 0 b) =
      ((2*π : ℝ) : ℂ) * (sechWeight b : ℂ) := by
  obtain ⟨p,q⟩ := beta_strip (a := 0) (by norm_num) b
  have e : (π:ℂ) * coord 0 b = π/2 + (b:ℂ)/4 * Complex.I := by
    unfold coord
    push_cast
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    field_simp
    ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ p q,
    Complex.Gamma_mul_Gamma_one_sub, add_sub_cancel, Complex.Gamma_one, div_one, e,
    Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, zero_mul, add_zero,
    one_mul, Complex.cos_mul_I, Complex.cosh, sechWeight]
  push_cast
  rw [neg_div, div_div_eq_mul_div, div_eq_mul_inv]
  ring

lemma integral_tilt (b : ℝ) : (∫ x in Ioo (0:ℝ) 1, tilt 0 b x) = (sechWeight b : ℂ) := by
  have p : (∫ x in Ioo (0:ℝ) 1, betaTerm (coord 0 b) x) =
      Complex.betaIntegral (coord 0 b) (1 - coord 0 b) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rfl
  erw [setIntegral_congr_fun measurableSet_Ioo (g := fun x =>
    ((2*π : ℝ) : ℂ)⁻¹ * betaTerm (coord 0 b) x) (fun x hx => beta_phase 0 b x hx),
    integral_const_mul, p, beta_eval, ← mul_assoc, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]

end Gibbs.CKG
