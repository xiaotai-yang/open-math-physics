import Gibbs.Conditioning.Commute
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A local bound for the hyperbolic tangent of the commutator

Differentiate along real dilations of the frequency. The derivative is
an average of two real-time rotations of the local commutator [D,A].
-/
noncomputable section
open Matrix Finset Real Set
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG

def response (u b : ℝ) := tanh (u*b/4)

lemma hasDeriv_response (u b : ℝ) : HasDerivAt (fun t => response t b)
    (1/4 * (multiplier u b * multiplier u b * b)) u := by
  have h : HasDerivAt (fun t : ℝ => t*b/4) (b/4) u := by
    simpa only [one_mul] using ((hasDerivAt_id' u).mul_const b).div_const 4
  have a : HasDerivAt (fun t => sinh (t*b/4)) (cosh (u*b/4) * (b/4)) u :=
    (Real.hasDerivAt_sinh _).comp u h
  have c : HasDerivAt (fun t => cosh (t*b/4)) (sinh (u*b/4) * (b/4)) u :=
    (Real.hasDerivAt_cosh _).comp u h
  have m := a.div c (cosh_pos _).ne'
  simp only [response,tanh_eq_sinh_div_cosh,multiplier_eq]
  convert m using 1
  have c := Real.cosh_pos (u*b/4)
  field_simp
  linear_combination -b * Real.cosh_sq_sub_sinh_sq (u*b/4)

namespace Energy
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι) (A : Op ι)

def doubleAverage (u : ℝ) : Op ι :=
  D.multiplierMap (multiplier u) (D.multiplierMap (multiplier u) (brack D.mat A))

lemma response_deriv (u : ℝ) :
    HasDerivAt (fun t => D.multiplierMap (response t) A)
      ((1/4:ℂ) • D.doubleAverage A u) u := by
  rw [doubleAverage,multiplier_compose,multiplier_bracket,multiplierMap,smul_sum]
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  have a := @HasDerivAt.smul_const ℝ _ (Op ι) _ _ u ℂ _ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ _) _ _
    (hasDeriv_response u (D.freq k)).ofReal_comp (D.piece k A)
  simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    smul_smul] using a

lemma response_zero : D.multiplierMap (response 0) A = 0 := by
  simp [multiplierMap,response]

theorem response_bound {E : Op ι} {K : ℝ} (h : SlowComm D E (brack D.mat A) K)
    (hk : 0 ≤ K) :
    ‖brack E (D.multiplierMap (response 1) A)‖ ≤ (1/4) * (sechCost * (sechCost * K)) := by
  have d (u : ℝ) : HasDerivAt (fun t => brack E (D.multiplierMap (response t) A))
      ((1/4:ℂ) • brack E (D.doubleAverage A u)) u := by
    have p := D.response_deriv A u
    rw [← map_smul]
    exact (p.const_mul E).sub (p.mul_const E)
  have m : ∀ u ∈ Ico (0:ℝ) 1, ‖(1/4:ℂ) • brack E (D.doubleAverage A u)‖ ≤
      (1/4) * (sechCost * (sechCost * K)) := by
    intro u hu
    have k : |u| ≤ 1 := (abs_of_nonneg hu.1).le.trans hu.2.le
    have s := ((h.average hk k).average (mul_nonneg sechCost_nonneg hk) k).now
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left s (by norm_num)
  have z := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x _ => (d x).hasDerivWithinAt) m
  rwa [response_zero,map_zero,sub_zero] at z

end Energy
end Gibbs
