import Gibbs.ChangeLevel.Log
import Gibbs.Trial.Order

/-! # An additive form of the comparison for the divided logarithm -/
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

omit [DecidableEq μ] [DecidableEq κ] in
lemma charged (Z : Matrix μ κ ℂ) (B : Op μ) :
    pair Z (B*Z) = pair (Z*Zᴴ) B := by
  rw [pair,pair,conjTranspose_mul,conjTranspose_conjTranspose,←Matrix.mul_assoc,
    trace_mul_comm,Matrix.mul_assoc]

lemma gap (p : D.PosDef) (g : 0 ≤ G) (m : Z*Zᴴ ≤ (a:ℂ) • D) (k : 0 ≤ a)
    (q : T.PosSemidef) :
    pair Z (act (gapLog D T) Z) ≤
      pair Z (act (gapLog (D+G) T) Z) + a * Envelope.mass G := by
  have b := Matrix.nonneg_iff_posSemidef.mp g
  have h : LogBound.sum D T ≤ LogBound.sum (D+G) T := by
    rw [LogBound.sum,LogBound.sum,map_add]
    exact add_le_add_left (le_add_of_nonneg_right
      (by rw [left_test];exact (b.kronecker PosSemidef.one).nonneg)) _
  have j := pair_mono (logarithm_mono (sum_pd (p.add_posSemidef b) q) (sum_pd p q) h) Z
  have y := extra p g m k
  rw [Skew.sub,←charged,←charged] at y
  rw [gapLog,gapLog,act_sub,act_sub,Skew.sub,Skew.sub,act_left,act_left]
  linarith


end Gibbs.ChangeLevel
