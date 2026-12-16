import Gibbs.LogBound.Root
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # The corrected logarithms and their square-root weight -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


local instance : CStarAlgebra (Op μ) where

def half (X : Op μ) := ((1/2:ℝ):ℂ) • lg X
def weight (X Y : Op μ) := CFC.sqrt (1 + half Y - half X)

lemma half_mono (p : X.PosDef) (q : Y.PosDef) (g : X ≤ Y) : half X ≤ half Y := by
  rw [half,half,Matrix.le_iff,←smul_sub]
  exact CkgGap.posSemidef_smul_nonneg (Matrix.le_iff.mp (logarithm_mono q p g)) (by norm_num)

lemma increase (p : X.PosDef) (q : Y.PosDef) (g : X ≤ Y) :
    1 ≤ (1 + half Y - half X) :=
  le_sub_iff_add_le.mpr (add_le_add_right (half_mono p q g) _)

lemma one_le (p : X.PosDef) (q : Y.PosDef) (g : X ≤ Y) :
    1 ≤ weight X Y := by
  have e := CFC.monotone_sqrt (increase p q g)
  exact (CFC.sqrt_one (A:=Op μ)).symm.le.trans e

lemma square (p : X.PosDef) (q : Y.PosDef) (g : X ≤ Y) :
    weight X Y * weight X Y = 1 + half Y - half X :=
  CFC.sqrt_mul_sqrt_self _ (zero_le_one.trans (increase p q g))

lemma half_bound (b : ℝ) (h : ‖lg X * A - A * lg X‖ ≤ 2*b) :
    ‖half X * A - A * half X‖ ≤ b := by
  rw [half,Matrix.smul_mul,Matrix.mul_smul,←smul_sub,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
  linarith only [h]

end Gibbs.LogBound
