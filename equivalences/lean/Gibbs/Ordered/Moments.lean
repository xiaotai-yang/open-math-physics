import Gibbs.Ordered.Fourth

/-! # Exponential moments as norms of two imaginary-time shifts -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

variable (X : Energy μ) (A : Op μ)

lemma diag_slope (i : μ × μ) :
    coeff X (brack X.mat A) i = (X.freq i:ℂ)*coeff X A i := by
  simp only [brack_apply,coeff,Energy.freq,Energy.toBasis_sub,Energy.toBasis_mul,
    Energy.toBasis_mat,sub_apply,diagonal_mul,mul_diagonal,Complex.ofReal_sub]
  ring

lemma diag_shift (s : ℝ) (i : μ × μ) :
    coeff X (X.slide s A) i = (exp (s*X.freq i):ℂ)*coeff X A i := by
  simp only [coeff,Energy.slide,Energy.freq,Energy.toBasis_mul,Energy.power,
    Energy.to_from,diagonal_mul,mul_diagonal]
  rw [mul_right_comm,←Complex.ofReal_mul,←exp_add]
  ring_nf

lemma norm_sum : ∑ i, ‖coeff X A i‖^2 = matHsNorm A^2 := by
  rw [←cart_sq,coeff_norm]

lemma shift_moment (s : ℝ) :
    ∑ i, exp (s*X.freq i)*‖coeff X A i‖^2 = matHsNorm (X.slide (s/2) A)^2 := by
  rw [←norm_sum X]
  apply sum_congr rfl
  intro i _
  rw [diag_shift,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _),
    sq (exp _),←exp_add,show s/2*X.freq i+s/2*X.freq i=s*X.freq i by ring]

lemma fourth_moment :
    ∑ i, (X.freq i)^4*‖coeff X A i‖^2 =
      matHsNorm (brack X.mat (brack X.mat A))^2 := by
  rw [←norm_sum X]
  apply sum_congr rfl
  intro i _
  rw [diag_slope,diag_slope,norm_mul,norm_mul,mul_pow,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]
  ring

lemma curvature {l : ℝ} (h : matHsNorm A = 1)
    (p : matHsNorm (X.slide (1/2) A)^2 + matHsNorm (X.slide (-(1/2)) A)^2 ≤ exp l) :
    matHsNorm (brack X.mat (brack X.mat A)) ≤ 4*l^2+20 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [←fourth_moment]
  apply fourth_bound
  · rw [norm_sum,h,one_pow]
  simp only [add_mul,sum_add_distrib]
  have b := shift_moment X A 1
  have c := shift_moment X A (-1)
  simp only [one_mul] at b
  simp only [neg_mul,neg_div,one_mul] at c
  rwa [b,c]

end Ordered
end Gibbs
