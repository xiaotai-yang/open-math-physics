import Gibbs.LogBound.Transfer
import Gibbs.Parent.Transpose

/-! # The row and column actions on the vectorized amplitude -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


open Double

lemma embed (f : Op μ →⋆ₐ[ℂ] Op κ) (k : A ≤ B) : f A ≤ f B := by
  rw [Matrix.le_iff,←map_sub]
  obtain ⟨R,e⟩ := CKG.psd_factor (Matrix.le_iff.mp k)
  rw [e,map_mul,embed_star]
  exact posSemidef_conjTranspose_mul_self _

omit [DecidableEq μ] in
lemma transposed (h : A * X * A ≤ ((b^2:ℝ):ℂ) • X) :
    Aᵀ * Xᵀ * Aᵀ ≤ ((b^2:ℝ):ℂ) • Xᵀ := by
  have e := (Matrix.le_iff.mp h).transpose
  rw [transpose_sub,transpose_smul,transpose_mul,transpose_mul,←Matrix.mul_assoc] at e
  exact Matrix.le_iff.mpr e

lemma lifted (f : Op μ →⋆ₐ[ℂ] Op κ) (h : A * X * A ≤ ((b^2:ℝ):ℂ) • X) :
    f A * f X * f A ≤ ((b^2:ℝ):ℂ) • f X := by
  rw [←map_mul,←map_mul,←map_smul]
  exact embed f h

lemma row_positive (p : X.PosDef) (κ : Type) [Fintype κ] [DecidableEq κ] :
    (leftOp μ κ X).PosDef := by
  rw [left_test]
  exact p.kronecker PosDef.one

lemma col_positive (μ : Type) [Fintype μ] [DecidableEq μ] (q : Z.PosDef) :
    (rightOp μ κ Zᵀ).PosDef := by
  rw [right_test]
  exact PosDef.one.kronecker q.transpose

end Gibbs.LogBound
