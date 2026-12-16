import Gibbs.Information.Charge

/-! # The information metric lies in a band of width one squared norm -/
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

theorem band (p : D.PosDef) (q : (Y*Yᴴ).PosDef) (Z : Matrix μ κ ℂ) :
    pair Z (act (gapLog D (Yᴴ*Y)) Z) ≤ metric D (Y*Yᴴ) (Z*Yᴴ) ∧
    metric D (Y*Yᴴ) (Z*Yᴴ) ≤ pair Z (act (gapLog D (Yᴴ*Y)) Z) + matHsNorm Z^2 := by
  let L := Energy.ofHermitian D p.isHermitian
  have e : L.mat = D := Energy.ofHermitian_mat _ _
  have v : L.mat.PosDef := e.symm ▸ p
  obtain ⟨P,R,m⟩ := Twins.matching q
  rw [←e,←m.col,gapLog_formula v m.psd,charge v m,mass L R]
  have g (i : μ) (j : κ) := weight (Levels.real_pos v i) (Twins.nonneg m.psd j)
  constructor
  · exact sum_le_sum fun j _ => sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (g i j).1 (sq_nonneg _)
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (g i j).2 (sq_nonneg _)

end Gibbs.Information
