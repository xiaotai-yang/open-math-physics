import Gibbs.Information.Upper

/-! # Self-adjointness and positivity of the divided logarithm -/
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

lemma adjoint (p : D.PosDef) (q : T.PosDef) (Z W : Matrix μ κ ℂ) :
    pair (K D T Z) W = pair Z (K D T W) := by
  let L := Energy.ofHermitian D p.isHermitian
  let R := Energy.ofHermitian T q.isHermitian
  have e : L.mat = D := Energy.ofHermitian_mat _ _
  have a : R.mat = T := Energy.ofHermitian_mat _ _
  have l : L.mat.PosDef := e.symm ▸ p
  have k : R.mat.PosDef := a.symm ▸ q
  rw [←e,←a,←read_pair L R,←read_pair L R Z,pair,pair,trace,trace]
  refine congrArg Complex.re ?_
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply,diag_apply,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply,conjTranspose_apply,Levels.coeff l k,Levels.coeff l k,
    StarMul.star_mul,Complex.star_def,Complex.conj_ofReal,mul_assoc]

lemma nonneg (p : D.PosDef) (q : T.PosDef) (Z : Matrix μ κ ℂ) :
    0 ≤ metric D T Z := by
  let L := Energy.ofHermitian D p.isHermitian
  let R := Energy.ofHermitian T q.isHermitian
  have e : L.mat = D := Energy.ofHermitian_mat _ _
  have a : R.mat = T := Energy.ofHermitian_mat _ _
  have l : L.mat.PosDef := e.symm ▸ p
  have k : R.mat.PosDef := a.symm ▸ q
  rw [←e,←a,spectrum l k]
  exact sum_nonneg fun j _ => sum_nonneg fun i _ => mul_nonneg
    (positive_coeff (Levels.real_pos l i) (Levels.real_pos k j)) (sq_nonneg _)

end Gibbs.Information
