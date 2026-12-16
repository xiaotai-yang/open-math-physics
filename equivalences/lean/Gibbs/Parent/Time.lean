import Gibbs.Parent.Bulk

/-! # The hyperbolic secant absorbs the time growth of the comparison -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {Q : Op κ} {r : ℝ}
open Alignment

def envelopeT (t : ℝ) := 2*tail 2 t

lemma envelopeT_int : Integrable envelopeT :=
  (tail_finite (r := 2) (by norm_num)).const_mul _

lemma envelopeT_nonneg (t : ℝ) : 0 ≤ envelopeT t := mul_nonneg zero_le_two (tail_nonneg _ _)

lemma density_le (t : ℝ) : Rows.density t * exp |t| ≤ envelopeT t := by
  have q : exp (2*π*|t|) ≤ exp (2*π*t)+exp (-(2*π*t)) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_nonneg _)
    rw [abs_of_nonpos h,mul_neg]
    exact le_add_of_nonneg_left (exp_nonneg _)
  rw [Rows.density,div_mul_eq_mul_div,envelopeT,tail,div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (by positivity))
  rw [mul_assoc,←exp_add]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact exp_le_exp.mpr (by nlinarith [Real.two_le_pi,abs_nonneg t])

def comparisonCost (r : ℝ) := bulkCost r * ∫ t, envelopeT t

lemma comparisonCost_nonneg (r : ℝ) : 0 ≤ comparisonCost r :=
  mul_nonneg (bulkCost_nonneg r) (integral_nonneg envelopeT_nonneg)

lemma Pair.weighted_bound (a : Pair F D P H Q r b) (t : ℝ) :
    ‖both F (weighted D.freq (channel D P) t) - weighted H.freq (channel H Q) t‖ ≤
      bulkCost r * b * envelopeT t := by
  rw [weighted,weighted,map_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (Rows.density_pos t).le]
  apply (mul_le_mul_of_nonneg_left (a.bulk_bound t) (Rows.density_pos t).le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (density_le t) (mul_nonneg (bulkCost_nonneg _) a.nonneg)

/-- A real-time comparison implies a comparison of the exact parent operators. -/
theorem Pair.comparison (a : Pair F D P H Q r b) :
    ‖both F (seed D P) - seed H Q‖ ≤ comparisonCost r * b := by
  refine (compare_integrals (both F) (weighted_int _ _) (weighted_int _ _)
    envelopeT_int a.weighted_bound).trans_eq ?_
  unfold comparisonCost
  ring

end Parent
end Gibbs
