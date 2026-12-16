import Gibbs.Information.Lift

/-! # The square of the corrected amplitude weight -/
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

def root (D : Op μ) (T : Op κ) := LogBound.weight (leftOp μ κ D) (LogBound.sum D T)

lemma row_le (q : T.PosSemidef) (D : Op μ) : leftOp μ κ D ≤ LogBound.sum D T := by
  rw [LogBound.sum,right_test]
  exact le_add_of_nonneg_right (PosSemidef.one.kronecker q.transpose).nonneg

lemma row_root (p : D.PosDef) (q : T.PosSemidef) :
    (root D T).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp
    (zero_le_one.trans (LogBound.one_le (LogBound.row_positive p κ)
      (sum_pd p q) (row_le q D)))).isHermitian

omit [DecidableEq μ] [DecidableEq κ] in
lemma twice {B : Op (μ × κ)} (h : B.IsHermitian) (Z : Matrix μ κ ℂ) :
    matHsNorm (act B Z)^2 = pair Z (act (B*B) Z) := by
  rw [←diag_pair,←vec_pair,←vec_pair Z,vec_act,vec_act,Skew.switch,h.eq,Matrix.mul_assoc]

omit [DecidableEq μ] [DecidableEq κ] in
lemma half (Z W : Matrix μ κ ℂ) :
    pair Z (((1/2:ℝ):ℂ) • W) = (1/2:ℝ)*pair Z W := by
  rw [pair,pair,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

lemma square (p : D.PosDef) (q : T.PosSemidef) (Z : Matrix μ κ ℂ) :
    matHsNorm (act (root D T) Z)^2 =
      matHsNorm Z^2 + (1/2:ℝ)*pair Z (act (gapLog D T) Z) := by
  have e : act (1:Op (μ × κ)) Z = Z := by apply Shift.vec_inj;rw [vec_act,Matrix.one_mul]
  rw [twice (row_root p q),root,LogBound.square (LogBound.row_positive p κ) (sum_pd p q)
    (row_le q D),add_sub_assoc,act_add,e,Shift.half_sub,act_sub,logarithm_left p,gapLog,
    act_sub,act_left,Skew.symm,Skew.add,diag_pair,Skew.symm _ Z,half]

end Gibbs.Information
