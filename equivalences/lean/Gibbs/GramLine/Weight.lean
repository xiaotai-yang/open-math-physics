import Gibbs.GramLine.Growth
import Mathlib.Analysis.Complex.Hadamard

/-! # Cancel the growth on vertical lines -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


def weighted (z : ℂ) := Complex.exp (3*z^2) * gram f Y z

lemma diff : Differentiable ℂ (weighted f Y) := by
  unfold weighted gram wave
  fun_prop

lemma weighted_le (z : ℂ) : ‖weighted f Y z‖ ≤
    exp (3*z.re^2+1) * innerCost f Y z.re := by
  rw [weighted, norm_mul, Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left (growth f Y z) (exp_pos _).le).trans
  rw [←mul_assoc,←exp_add]
  have e : (3*z^2).re+(3*z.im^2+1) = 3*z.re^2+1 := by
    simp only [sq,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  rw [e]

lemma lower (t : ℝ) : innerCost f Y t ≤ ‖weighted f Y t‖ := by
  rw [weighted,norm_mul,Complex.norm_exp,←real]
  apply (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [one_le_exp_iff]
  norm_num [sq,Complex.mul_re,Complex.mul_im]
  nlinarith [sq_nonneg t]

end Gibbs.GramLine
