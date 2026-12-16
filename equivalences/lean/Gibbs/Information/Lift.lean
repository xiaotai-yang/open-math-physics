import Gibbs.Information.Band

/-! # Spectral logarithm of the row action and positivity of the pairing -/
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

lemma logarithm_left (p : D.PosDef) (Z : Matrix μ κ ℂ) :
    act (lg (leftOp μ κ D)) Z = lg D * Z := by
  let L := Energy.ofHermitian D p.isHermitian
  let R := CKG.flat κ
  have e : L.mat = D := Energy.ofHermitian_mat _ _
  have a : L.mat.PosDef := e.symm ▸ p
  have b : R.mat = 0 := by simp [R]
  have j : R.mat.PosSemidef := b.symm ▸ PosSemidef.zero
  have r : leftOp μ κ D = LogBound.sum L.mat R.mat := by
    rw [LogBound.sum,e,b,transpose_zero,map_zero,add_zero]
  apply Levels.injective L R
  ext i k : 1
  rw [r,Twins.logarithm a j,←e,Twins.coordinate,Levels.logarithm a,diagonal_mul,
    show R.E k = 0 from rfl,add_zero]

omit [DecidableEq μ] [DecidableEq κ] in
lemma vec_pair (Z W : Matrix μ κ ℂ) : pair (vec Z) (vec W) = pair Z W := by
  rw [pair,pair,vec_inner]

omit [DecidableEq μ] [DecidableEq κ] in
lemma pair_mono {B C : Op (μ × κ)} (h : B ≤ C) (Z : Matrix μ κ ℂ) :
    pair Z (act B Z) ≤ pair Z (act C Z) := by
  rw [←vec_pair,←vec_pair Z (act C Z),vec_act,vec_act,pair,pair]
  have a := Envelope.nonneg ((Matrix.le_iff.mp h).conjTranspose_mul_mul_same (vec Z)).nonneg
  rw [Envelope.mass,Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re] at a
  exact sub_nonneg.mp a

end Gibbs.Information
