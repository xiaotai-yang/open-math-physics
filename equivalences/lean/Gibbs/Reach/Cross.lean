import Gibbs.Reach.Reflect

/-! # One small difference and one summable factor -/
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

lemma mix_change {A B X Y : Op μ} (l : ‖X‖ ≤ a) (k : ‖B‖ ≤ b)
    (m : ‖A-X‖ ≤ c) (n : ‖B-Y‖ ≤ c) :
    ‖A*B-X*Y‖ ≤ c*(a+b) := by
  rw [show A*B-X*Y = X*(B-Y)+(A-X)*B by noncomm_ring,mul_add,mul_comm c a]
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
    ((norm_mul_le _ _).trans ?_))
  · exact mul_le_mul l n (norm_nonneg _) ((norm_nonneg _).trans l)
  exact mul_le_mul m k (norm_nonneg _) ((norm_nonneg _).trans m)

lemma cross_change (h : Parent.Pair f D P E Q r b) (u : ℝ) :
    ‖both f (Lift.cross D (jump D P u)) - Lift.cross E (jump E Q u)‖ ≤
      Parent.multiplier * b * envelopeR r u := by
  rw [Lift.cross,Lift.cross,map_mul,left,reflected _ h.left,reflected _ h.right,
    right h.real,embed_star,embed_star,envelopeR,mul_add (front r)]
  apply mix_change
  · apply (embed_norm _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact bound h.right_tail h.pos _
  · refine (embed_norm _ _).trans ((transpose_le _).trans ?_)
    rw [l2_opNorm_conjTranspose,show -1-u = -(u+1) by ring]
    refine (embed_norm _ _).trans ((bound h.left_tail h.pos _).trans_eq ?_)
    rw [Rows.tail,Rows.tail,abs_neg]
  · rw [Lift.row,Lift.row,←map_sub,←conjTranspose_sub]
    apply (embed_norm _ _).trans
    rw [l2_opNorm_conjTranspose]
    exact distance h _
  · apply right_le.trans
    rw [←conjTranspose_sub,l2_opNorm_conjTranspose]
    exact distance h _

def expense (r : ℝ) := Parent.multiplier * ∫ u, envelopeR r u

lemma total_cross (h : Parent.Pair f D P E Q r b) :
    ‖both f (∫ u, Lift.cross D (jump D P u)) - ∫ u, Lift.cross E (jump E Q u)‖ ≤
      expense r * b := by
  refine (compare_integrals (both f) ((Synthesis.frame D).cross P).1
    ((Synthesis.frame E).cross Q).1 (envelopeR_int h.pos) (cross_change h)).trans_eq ?_
  unfold expense
  ring


end Gibbs.Reach
