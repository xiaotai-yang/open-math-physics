import Gibbs.Flux.Gradient

/-! # An exact identity for the correction and the excess logarithm -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

lemma level (p : D.PosDef) (q : N.PosSemidef) (S : Op μ) (Z : Matrix μ κ ℂ) :
    2*pair Z (act (LogBound.half (LogBound.sum D N) -
      leftOp μ κ (LogBound.half S)) Z) =
      2 * matHsNorm (act (root D N) Z)^2 - 2 * matHsNorm Z^2 +
        pair (Z*Zᴴ) (lg D-lg S) := by
  have e : LogBound.half (LogBound.sum D N) - leftOp μ κ (LogBound.half S) =
      ((1/2:ℝ):ℂ) • (lg (LogBound.sum D N)-leftOp μ κ (lg S)) := by
    rw [LogBound.half,LogBound.half,map_smul,smul_sub]
  have u (A : Op (μ × κ)) : act (((1/2:ℝ):ℂ) • A) Z =
      ((1/2:ℝ):ℂ) • act A Z := map_smul (applyTo Z) _ _
  rw [e,u,Information.half,square p q,gapLog,act_sub,act_sub,act_left,act_left,
    Skew.sub,Skew.sub,Skew.sub,ChangeLevel.charged,ChangeLevel.charged]
  ring

theorem identity (p : D.PosDef) (q : N.PosSemidef)
    (m : Op μ) (Y : Matrix μ κ ℂ) (R : Op (μ × κ)) :
    2 * current (vec Y) (testOp m Y) R =
      2 * matHsNorm (act (root D N) (act R Y))^2 -
      2 * matHsNorm (act R Y)^2 +
      pair (act R Y * (act R Y)ᴴ) (lg D-lg (Y*Yᴴ)) +
      2 * pair (R*vec Y) (error m D N Y R) := by
  rw [first m D N,mul_add,level p q,add_comm]


end Gibbs.Flux
