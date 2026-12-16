import Gibbs.Information.Square

/-! # The metric is controlled by any upper correction to the column -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma inc (p : D.PosDef) (q : T.PosSemidef) (h : T ≤ N) (Z : Matrix μ κ ℂ) :
    pair Z (act (gapLog D T) Z) ≤ pair Z (act (gapLog D N) Z) := by
  have r := Matrix.le_iff.mp h
  have m := (PosSemidef.one (n:=μ)).kronecker r.transpose
  have a : LogBound.sum D T ≤ LogBound.sum D N := by
    rw [LogBound.sum,LogBound.sum]
    apply add_le_add_right
    rw [Matrix.le_iff,←map_sub,←transpose_sub,right_test]
    exact m
  exact pair_mono (sub_le_sub_right (Loewner.logarithm_mono
    (sum_pd p (Matrix.nonneg_iff_posSemidef.mp (q.nonneg.trans h)))
    (sum_pd p q) a) _) Z

theorem upper (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (h : Yᴴ*Y ≤ N)
    (Z : Matrix μ κ ℂ) :
    metric D (Y*Yᴴ) (Z*Yᴴ) + matHsNorm Z^2 ≤ 2 * matHsNorm (act (root D N) Z)^2 := by
  have j := posSemidef_conjTranspose_mul_self Y
  rw [square p (Matrix.nonneg_iff_posSemidef.mp (j.nonneg.trans h))]
  linarith only [(band p q Z).2,inc p j h Z]

theorem lower (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (Z : Matrix μ κ ℂ) :
    2 * matHsNorm (act (root D (Yᴴ*Y)) Z)^2 ≤
      metric D (Y*Yᴴ) (Z*Yᴴ) + 2*matHsNorm Z^2 := by
  rw [square p (posSemidef_conjTranspose_mul_self Y)]
  linarith only [(band p q Z).1]

end Gibbs.Information
