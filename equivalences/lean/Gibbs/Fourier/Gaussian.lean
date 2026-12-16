import Gibbs.CKG.Filter
import Gibbs.Hamiltonian.Evolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The scalar Gaussian identities

The frequency overlap of two unweighted jump amplitudes is the Fourier
transform of a probability density on real time. This identity for two
real numbers suffices for all the operator estimates.
-/
noncomputable section
open Real MeasureTheory
namespace Gibbs.CKG

def bare (u ν : ℝ) := (√(√(2*π)))⁻¹ * exp (- (u-ν)^2 / 4)
def overlap (ν μ : ℝ) := exp (- (ν-μ)^2 / 8)
def density (t : ℝ) := (√(π/2))⁻¹ * exp (-2*t^2)

lemma bare_mul (ν μ u : ℝ) :
    bare u ν * bare u μ =
      (overlap ν μ * (√(2*π))⁻¹) * exp (-(1/2) * (u - (ν+μ)/2)^2) := by
  unfold bare overlap
  rw [mul_mul_mul_comm, ← sq, inv_pow, sq_sqrt (sqrt_nonneg _), ← exp_add,
    mul_comm (exp _), mul_assoc, ← exp_add]
  congr 2
  ring

lemma bare_integrable (ν μ : ℝ) : Integrable (fun u => bare u ν * bare u μ) := by
  simp_rw [bare_mul]
  exact ((integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).comp_sub_right
    ((ν+μ)/2)).const_mul _

lemma bare_overlap (ν μ : ℝ) : (∫ u, bare u ν * bare u μ) = overlap ν μ := by
  simp_rw [bare_mul]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => exp (-(1/2) * u^2)),
    integral_gaussian, show π / (1/2) = 2*π by ring, mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

def rejectAmplitude (u ν : ℝ) := √(1 - exp (-max (u+1/2) 0)) * bare u ν

lemma reject_product (u ν μ : ℝ) : rejectAmplitude u ν * rejectAmplitude u μ =
    bare u ν * bare u μ - integrand ν μ u := by
  have e : 0 ≤ 1 - exp (-max (u+1/2) 0) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  unfold rejectAmplitude
  rw [mul_mul_mul_comm, ← sq, sq_sqrt e, sub_mul, one_mul]
  congr 1
  unfold integrand amplitude bare
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (exp _), mul_left_comm, ← exp_add, ← exp_add,
    ← exp_add]
  congr 2
  ring

lemma density_pos (t : ℝ) : 0 < density t := by unfold density; positivity

lemma density_integrable : Integrable density :=
  (integrable_exp_neg_mul_sq (show (0:ℝ) < 2 by norm_num)).const_mul _

lemma density_mass : (∫ t, density t) = 1 := by
  unfold density
  rw [integral_const_mul, integral_gaussian, inv_mul_cancel₀ (by positivity)]

lemma phase_integrable (ν : ℝ) : Integrable (fun t => (density t : ℂ) * phase ν t) := by
  apply density_integrable.mono'
  · unfold density phase
    exact (by fun_prop : Continuous _).aestronglyMeasurable
  · apply ae_of_all
    intro t
    simp [Real.norm_of_nonneg (density_pos t).le]

theorem gaussian_identity (ν μ : ℝ) :
    (∫ t : ℝ, (density t : ℂ) * phase (μ-ν) t) = (overlap ν μ : ℂ) := by
  have e (t : ℝ) : (density t : ℂ) * phase (μ-ν) t =
      (↑(√(π/2)) : ℂ)⁻¹ * (Complex.exp (Complex.I * (↑(μ-ν) : ℂ) * (t:ℂ)) *
        Complex.exp (-2 * (t:ℂ)^2)) := by
    simp only [density, phase, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow]
    rw [mul_assoc, mul_comm (Complex.exp _)]
    congr 3
    ring
  have b := fourierIntegral_gaussian (b := 2) (by norm_num) ((μ-ν:ℝ) : ℂ)
  have g : (↑(√(π/2)) : ℂ) = (↑π/2 : ℂ) ^ (1/2 : ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp_rw [e]
  erw [integral_const_mul, b, ← g, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul,
    overlap, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

end Gibbs.CKG
