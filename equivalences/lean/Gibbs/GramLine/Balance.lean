import Gibbs.GramLine.Midpoint
import Gibbs.Parent.Time

/-! # A linear energy comparison with exponentially small additive loss -/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
namespace Gibbs.GramLine
open CkgGap CKG Rows
variable {t s u v x y a b ν ω : ℝ} {z : ℂ}
  {μ ι : Type} [Fintype μ] [Fintype ι] {A B : Op μ}
variable (f : ι → ℝ) (Y : ι → Op μ)


def price (T : ℝ) := exp (24*T^2+2+T)

lemma price_pos (T : ℝ) : 0 < price T := exp_pos _

lemma pay {T M H : ℝ} (m : 0 ≤ M) (h : 0 ≤ H) (p : |t| ≤ T) :
    √(cap t * H) * √(cap t * M) ≤ M * exp (-T) + price T * H := by
  have ht := (cap_pos t).le
  have e : cap t ^ 2 ≤ price T * exp (-T) := by
    rw [cap,price,sq,←exp_add,←exp_add,exp_le_exp]
    nlinarith [sq_le_sq.mpr (p.trans (le_abs_self T))]
  have a := mul_le_mul_of_nonneg_right e (mul_nonneg h m)
  have b := price_pos T
  have k : (√(cap t * H) * √(cap t * M))^2 ≤ (M * exp (-T) + price T * H)^2 := by
    rw [mul_pow,sq_sqrt (mul_nonneg ht h),sq_sqrt (mul_nonneg ht m)]
    nlinarith [sq_nonneg (M * exp (-T) - price T * H),mul_nonneg
      (mul_nonneg b.le h) (mul_nonneg m (exp_pos (-T)).le)]
  exact le_of_sq_le_sq k (by positivity)

end Gibbs.GramLine
