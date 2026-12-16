import Gibbs.Shift.Difference

/-! # Changing levels costs only the trace of the two corrections -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

/-- The corrected logarithmic weight differs from the original one by at most
the sum of the two square-root traces times the sizes of the two factors.
The row amplitude has full row rank. No lower bound on its singular values
is needed and the column density may have a kernel. -/
theorem changing (p : (Y*Yᴴ).PosDef) (g : 0 ≤ G) (h : 0 ≤ H) (z : (Yᴴ*Y+H).PosDef)
    (A : Op μ) (B : Op κ) :
    matHsNorm (act (LogBound.half (LogBound.sum (Y*Yᴴ+G) (Yᴴ*Y+H)) -
      LogBound.half (LogBound.sum (Y*Yᴴ) (Yᴴ*Y))) (A*Y-Y*B)) ≤
      (‖A‖+‖B‖)*(√(Envelope.mass G)+√(Envelope.mass H)) := by
  have c := posSemidef_conjTranspose_mul_self Y
  have t := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have k := level t z p.posSemidef c (sum_pd p c) g h
    (add_nonneg (norm_nonneg A) (norm_nonneg B)) (fun _ r => residual p A B r)
  rw [half_sub,Ordered.hs_smul,Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)

end Gibbs.Shift
