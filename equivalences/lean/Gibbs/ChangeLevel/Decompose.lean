import Gibbs.ChangeLevel.Metric

/-! # Separate the shift of the numerator from the change of reference -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ChangeLevel
open Information Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

def defect (D : Op μ) (N : Op κ) (S : Op μ) (T : Op κ) (Z : Matrix μ κ ℂ) :=
  act (LogBound.half (LogBound.sum D N) - LogBound.half (LogBound.sum S T)) Z

lemma identity (p : D.PosDef) (q : N.PosSemidef)
    (A S : Op μ) (T : Op κ) (Z : Matrix μ κ ℂ) :
    2 * matHsNorm (act (root D N) Z)^2 =
      2 * matHsNorm Z^2 + 2 * pair Z (defect D N S T Z) +
      pair Z (act (lg (LogBound.sum S T) - leftOp μ κ (lg A)) Z) +
      pair (Z*Zᴴ) (lg A - lg D) := by
  rw [square p q,defect,Shift.half_sub,Information.half,gapLog,act_sub,act_sub,act_sub,
    act_left,act_left,Skew.sub,Skew.sub,Skew.sub,Skew.sub,charged,charged]
  ring

lemma order (p : S.PosDef) (q : T.PosSemidef) (h : S ≤ A) (Z : Matrix μ κ ℂ) :
    pair Z (act (lg (LogBound.sum S T) - leftOp μ κ (lg A)) Z) ≤
    pair Z (act (gapLog A T) Z) := by
  have l : LogBound.sum S T ≤ LogBound.sum A T := by
    rw [LogBound.sum,LogBound.sum]
    apply add_le_add_left
    rw [Matrix.le_iff,←map_sub,left_test]
    exact (Matrix.le_iff.mp h).kronecker PosSemidef.one
  exact pair_mono (sub_le_sub_right (logarithm_mono (sum_pd (Trial.enlarge p h) q)
    (sum_pd p q) l) _) _


end Gibbs.ChangeLevel
