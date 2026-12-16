import Gibbs.Reach.Cross

/-! # The doubled drift has the same locality scale as the orbit -/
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

lemma loss_change [Nonempty κ] (h : Parent.Pair f D P E Q r b) (m : ‖P‖ ≤ 1) (l : ‖Q‖ ≤ 1) :
    ‖f (D.modes P).lossᴴ - (E.modes Q).lossᴴ‖ ≤ Modes.lossCost * b := by
  have p : ((D.modes P).embed f).UnitBound := by
    intro t
    rw [Modes.signal_embed]
    exact (embed_norm _ _).trans (modes_unit D m t)
  have w : ((D.modes P).embed f).Close (E.modes Q) b := by
    intro t
    rw [Modes.signal_embed,Energy.modes_signal,Energy.modes_signal]
    exact h.close t
  rw [embed_star,←conjTranspose_sub,l2_opNorm_conjTranspose,←Modes.loss_embed]
  exact Modes.loss_difference h.nonneg p (modes_unit E l) w

def cost (r : ℝ) := Modes.lossCost + Modes.lossCost + expense r

lemma cost_nonneg (r : ℝ) : 0 ≤ cost r :=
  add_nonneg (add_nonneg Modes.lossCost_nonneg Modes.lossCost_nonneg)
    (mul_nonneg Parent.multiplier_pos.le (integral_nonneg (envelopeR_nonneg _)))

lemma drift_change [Nonempty κ] (h : Parent.Pair f D P E Q r b)
    (m : ‖P‖ ≤ 1) (l : ‖Q‖ ≤ 1) :
    ‖both f (Synthesis.driftOp D P)-Synthesis.driftOp E Q‖ ≤ cost r*b := by
  have a := loss_change h m l
  rw [Synthesis.driftOp,Synthesis.driftOp,map_sub,map_add,left,right h.real,
    sub_sub_sub_comm,add_sub_add_comm,cost,add_mul,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ?_ (right_le.trans a))) (total_cross h))
  rw [Lift.row,Lift.row,←map_sub]
  exact (embed_norm _ _).trans a


end Gibbs.Reach
