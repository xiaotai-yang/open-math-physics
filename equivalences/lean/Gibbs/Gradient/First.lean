import Gibbs.Gradient.Mode

/-! # A single residual test controls the entropy gradient -/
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

lemma residual_sum (d : Compatible D f m) (g : Op ι →⋆ₐ[ℂ] Op κ)
    (A : Op ι) (Y : Matrix μ κ ℂ) :
    (2:ℂ) • remainder D f g m Y A =
      ∑ j, Twins.extra (f (D.piece j A)) (g (D.piece j A)) (D.freq j) Y := by
  let T := rowMap D f g (grad m Y) -
    (action (level m (Y*Yᴴ) (Yᴴ*Y))).comp (rowMap D f g Y)
  change (2:ℂ) • T A = _
  conv_lhs => rw [←D.pieces A,map_sum,Finset.smul_sum]
  exact sum_congr rfl fun j _ => d.remainder g Y A j

theorem first (d : Compatible D f m) (p : (Y*Yᴴ).PosDef)
    (k : 0 ≤ a) (h : Control D f g Y A a) (b : Control D f g Y (FilteredList.flip D A) a) :
    matHsNorm (remainder D f g m Y A) ≤ (Multiplier.constant/2)*a := by
  have e := Twins.estimate p k h.bound b.flip.bound
  rw [←residual_sum d,hs_smul,Complex.norm_ofNat] at e
  linarith

end Gibbs.Gradient
