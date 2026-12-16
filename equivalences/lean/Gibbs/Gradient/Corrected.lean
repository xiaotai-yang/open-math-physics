import Gibbs.Gradient.First

/-! # The first-order bound at corrected row and column levels -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Gradient
open CkgGap Ordered Alignment Double Loewner Shift FilteredList Regularization
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S G m : Op μ} {T H : Op κ} {A C : Op ι}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ} {D : Energy ι}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op κ}

theorem corrected (d : Compatible D f m) (p : (Y*Yᴴ).PosDef)
    (k : 0 ≤ a) (h : Control D f g Y A a) (b : Control D f g Y (FilteredList.flip D A) a)
    (n : 0 ≤ G) (l : 0 ≤ H) (u : (Yᴴ*Y+H).PosDef) :
    matHsNorm (test D f g A (grad m Y) -
      act (level m (Y*Yᴴ+G) (Yᴴ*Y+H)) (test D f g A Y)) ≤
      Multiplier.constant/2*a + (‖f A‖+‖g (D.slide (1/2) A)‖)*
        (√(Envelope.mass G)+√(Envelope.mass H)) := by
  apply (hs_tri _ (act (level m (Y*Yᴴ) (Yᴴ*Y)) (test D f g A Y)) _).trans
  refine add_le_add (first d p k h b) ?_
  rw [hs_rev,←act_sub,level,level,sub_sub_sub_cancel_right]
  exact changing p n l u _ _

end Gibbs.Gradient
