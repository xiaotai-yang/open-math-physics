import Gibbs.Binning.Nearby

/-! # The finite approximation has an exponential spatial bound independent of the mesh -/
noncomputable section
open Real Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs.Binning
open CKG Rows Parent Double Alignment

variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P : Op μ} {G : Energy κ} {Q : Op κ}
  {F : Op μ →⋆ₐ[ℂ] Op κ} {r u v t a b c ε : ℝ}
variable (B : Bins r ε)


lemma comparison (h : Pair F D P G Q r b) :
    ‖both F (gram B D P) - gram B G Q‖ ≤ 2 * bulkCost r * b := by
  have e (v : ℝ) :
      ‖both F (term B D P v) - term B G Q v‖ ≤
        3 * (2 * Parent.multiplier * b) * envelopeR r v := by
    rw [term,term,map_mul,embed_star]
    exact cross ((embed_norm _ _).trans (sample_le B h.left_tail h.pos h.left _))
      (h.right_tail.row_bound h.pos h.right 0 _) (sample_diff B h _) (row_diff h _)
  rw [←integral,←integral]
  apply (compare_integrals (both F) (finite B _ _) (finite B _ _)
    (envelopeR_int h.pos) e).trans
  have k := mul_nonneg (bulkCost_nonneg r) h.nonneg
  have p : 3*(2*Parent.multiplier*b)*(∫ u, envelopeR r u) = 3/2 * (bulkCost r * b) := by
    unfold bulkCost
    ring
  rw [p, mul_assoc 2]
  exact mul_le_mul_of_nonneg_right (by norm_num) k

def residual (D : Energy μ) (P : Op μ) := GramLine.jumpGram D P - gram B D P

lemma res_norm (a : Decay D P r) (p : 0 < r) (h : P.IsHermitian) (l : ‖P‖ ≤ 1) :
    ‖residual B D P‖ ≤ ε * ∫ u, envelopeR r u := by
  rw [residual,norm_sub_rev]
  exact close B a p h l

lemma res_diff (h : Pair F D P G Q r b) :
    ‖both F (residual B D P) - residual B G Q‖ ≤ 3 * bulkCost r * b := by
  rw [residual,residual,map_sub,sub_sub_sub_comm]
  have z := h.bulk_bound 0
  rw [abs_zero,exp_zero,mul_one] at z
  exact (norm_sub_le _ _).trans ((add_le_add z (comparison B h)).trans_eq (by ring))

end Gibbs.Binning
