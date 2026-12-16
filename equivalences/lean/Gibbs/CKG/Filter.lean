import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-!
# Exact Gaussian CKG coefficients

Energies are scaled by β, so the filter width is one. Multiplying two jump
amplitudes includes the shifted Metropolis acceptance precisely once. The
reflection in the integration variable is u ↦ −1−u.
-/
noncomputable section
open MeasureTheory Real
namespace Gibbs.CKG

def amplitude (u ν : ℝ) :=
  (√(√(2*π)))⁻¹ * exp (- (u-ν)^2 / 4 - max (u+1/2) 0 / 2)

def integrand (ν μ u : ℝ) := amplitude u ν * amplitude u μ

def coeff (ν μ : ℝ) : ℝ := ∫ u : ℝ, integrand ν μ u

lemma amplitude_pos (u ν : ℝ) : 0 < amplitude u ν := by
  unfold amplitude
  positivity

lemma integrand_pos (ν μ u : ℝ) : 0 < integrand ν μ u :=
  mul_pos (amplitude_pos _ _) (amplitude_pos _ _)

lemma integrand_continuous (ν μ : ℝ) : Continuous (integrand ν μ) := by
  unfold integrand amplitude
  fun_prop

lemma integrand_bound (ν μ u : ℝ) :
    integrand ν μ u ≤ (exp (- (ν-μ)^2 / 8) * (√(2*π))⁻¹) *
      exp (-(1/2) * (u - (ν+μ)/2)^2) := by
  unfold integrand amplitude
  rw [mul_mul_mul_comm, ← sq, inv_pow, sq_sqrt (sqrt_nonneg _), ← exp_add,
    mul_comm (exp _), mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith [le_max_right (u+1/2) 0])

lemma integrand_integrable (ν μ : ℝ) : Integrable (integrand ν μ) := by
  have h := ((integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).comp_sub_right
    ((ν+μ)/2)).const_mul (exp (- (ν-μ)^2 / 8) * (√(2*π))⁻¹)
  refine h.mono' (integrand_continuous ν μ).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (integrand_pos ν μ u).le]
  exact integrand_bound ν μ u

lemma coeff_pos (ν μ : ℝ) : 0 < coeff ν μ :=
  integral_pos_of_integrable_nonneg_nonzero (integrand_continuous ν μ) (integrand_integrable ν μ)
    (fun u => (integrand_pos _ _ u).le) (integrand_pos ν μ 0).ne'

lemma coeff_bound (ν μ : ℝ) : coeff ν μ ≤ exp (- (ν-μ)^2 / 8) := by
  have h := ((integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).comp_sub_right
    ((ν+μ)/2)).const_mul (exp (- (ν-μ)^2 / 8) * (√(2*π))⁻¹)
  apply (integral_mono (integrand_integrable ν μ) h (integrand_bound ν μ)).trans_eq
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => exp (-(1/2) * u^2)),
    integral_gaussian, show π / (1/2) = 2*π by ring, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

lemma coeff_le_one (ν μ : ℝ) : coeff ν μ ≤ 1 :=
  (coeff_bound ν μ).trans (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (ν-μ)]))

lemma coeff_symm (ν μ : ℝ) : coeff ν μ = coeff μ ν := by
  unfold coeff
  have h : integrand ν μ = integrand μ ν := funext fun _ => mul_comm _ _
  rw [h]

lemma reflect_amplitude (u ν : ℝ) :
    amplitude (-1-u) (-ν) = exp (ν/2) * amplitude u ν := by
  have k : max (-1-u+1/2) 0 = max (u+1/2) 0 - (u+1/2) := by
    rcases le_total 0 (u+1/2) with h|h
    · rw [max_eq_left h, max_eq_right (by linarith : -1-u+1/2 ≤ 0), sub_self]
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -1-u+1/2)]
      ring
  unfold amplitude
  rw [mul_left_comm (exp _), ← exp_add, k]
  congr 2
  ring

/-- Detailed balance for a pair of possibly distinct frequencies. -/
theorem reflect_coeff (ν μ : ℝ) :
    coeff (-ν) (-μ) = exp ((ν+μ)/2) * coeff ν μ := by
  unfold coeff
  rw [← integral_sub_left_eq_self _ volume (-1), ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  change integrand (-ν) (-μ) (-1-u) = exp ((ν+μ)/2) * integrand ν μ u
  rw [integrand, reflect_amplitude, reflect_amplitude, mul_mul_mul_comm, ← exp_add, ← add_div]
  rfl

end Gibbs.CKG
