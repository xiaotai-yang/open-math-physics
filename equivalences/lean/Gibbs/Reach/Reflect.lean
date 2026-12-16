import Gibbs.Reach.Row
import Gibbs.Synthesis.Path

/-! # Locality of the two factors in the crossed gain -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Reach
open Alignment CkgGap Double CKG Parent Rows Register FinitePatch Direct Sandwich
variable {d R p q n : ℕ} {x y : Site d} {Λ : Region d} {H : Sample d} {F : Family d}
  {J K b c a r u v : ℝ} {G : Layout d}
  {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {E : Energy κ} {Q : Op κ} {f : Op μ →⋆ₐ[ℂ] Op κ}

lemma left (f : Op μ →⋆ₐ[ℂ] Op κ) (A : Op μ) :
    both f (Lift.row A) = Lift.row (f A) := by
  rw [Lift.row,Lift.row,left_test,left_test,both,tensor_test,map_one]

lemma right (m : RealForm f) (A : Op μ) :
    both f (rightOp μ μ Aᵀ) = rightOp κ κ (f A)ᵀ := by
  rw [right_test,right_test,both,tensor_test,map_one,m]

lemma right_le {A B : Op μ} :
    ‖rightOp μ μ Aᵀ - rightOp μ μ Bᵀ‖ ≤ ‖A-B‖ := by
  rw [←map_sub,←transpose_sub]
  exact (embed_norm _ _).trans (transpose_le _)

lemma reflected (D : Energy μ) (h : P.IsHermitian) (u : ℝ) :
    Lift.col D (jump D P u) = rightOp μ μ (jump D P (-1-u))ᴴᵀ := by
  have z := partner_eq D h 0 u
  simp only [partner,evolved,Energy.rotate,flow_zero,ContinuousLinearMap.one_apply] at z
  rw [Lift.col,z]

lemma bound (h : Parent.Decay D P r) (e : 0 < r) (u : ℝ) :
    ‖jump D P u‖ ≤ front r * Rows.tail r u := by
  simpa only [evolved,Energy.rotate,flow_zero,ContinuousLinearMap.one_apply] using h.bound e 0 u

lemma distance (h : Parent.Pair f D P E Q r b) (u : ℝ) :
    ‖f (jump D P u) - jump E Q u‖ ≤ Parent.multiplier * b := by
  simpa only [evolved,Energy.rotate,flow_zero,ContinuousLinearMap.one_apply,abs_zero,
    exp_zero,mul_one] using h.close.close h.nonneg 0 u


end Gibbs.Reach
