import Gibbs.Loewner.Scalar

/-! # Entrywise evaluation and transition to the variational kernel -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma coeff (p : 0 < x) (q : 0 < y) :
    (∫ t in (0:ℝ)..1, (mix x t)⁻¹ * (mix y t)⁻¹) = slope x y := by
  have c {z : ℝ} (k : 0 < z) : ContinuousOn (fun t => (mix z t)⁻¹) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (show ContinuousOn (mix z) (Set.Icc (0:ℝ) 1) by unfold mix;fun_prop).inv₀
      (fun _ h => (mix_pos k h).ne')
  have t := (ContinuousOn.mul (c p) (c q)).intervalIntegrable (μ:=volume)
  by_cases h : x=y
  · subst y
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v l =>
      diagonal p (show v ∈ Set.Icc (0:ℝ) 1 by simpa using l)) t
    simpa [mix,slope] using e
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v l =>
    different p q h (show v ∈ Set.Icc (0:ℝ) 1 by simpa using l)) t
  simpa [mix,slope,h] using e

lemma symmetric (x y : ℝ) : slope x y = slope y x := by
  by_cases h : x=y
  · rw [h]
  rw [slope,slope,if_neg h,if_neg (Ne.symm h),←neg_sub (log x) (log y),
    ←neg_sub x y,neg_div_neg_eq]

lemma positive_coeff (p : 0 < x) (q : 0 < y) : 0 ≤ slope x y := by
  rw [←coeff p q]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ h =>
    mul_nonneg (inv_nonneg.mpr (mix_pos p h).le) (inv_nonneg.mpr (mix_pos q h).le)

end Gibbs.Loewner
