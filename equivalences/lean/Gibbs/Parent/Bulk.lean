import Gibbs.Parent.Envelope

/-! # The difference of two Gram operators has one small factor and one decaying factor -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {Q : Op κ} {r : ℝ}
open Alignment

lemma square_change {M N : Op μ} (a : ‖M‖ ≤ x) (b : ‖N‖ ≤ x) (k : ‖M-N‖ ≤ y) :
    ‖Mᴴ*M-Nᴴ*N‖ ≤ 2*y*x := by
  rw [show Mᴴ*M-Nᴴ*N = (M-N)ᴴ*M+Nᴴ*(M-N) by rw [conjTranspose_sub];noncomm_ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose,mul_comm ‖N‖]
  have p := (norm_nonneg _).trans k
  exact (add_le_add (mul_le_mul k a (norm_nonneg _) p)
    (mul_le_mul k b (norm_nonneg _) p)).trans_eq (by ring)

structure Pair (F : Op μ →⋆ₐ[ℂ] Op κ) (D : Energy μ) (P : Op μ) (H : Energy κ)
    (Q : Op κ) (r b : ℝ) : Prop where
  real : RealForm F
  left : P.IsHermitian
  right : Q.IsHermitian
  left_tail : Decay D P r
  right_tail : Decay H Q r
  pos : 0 < r
  nonneg : 0 ≤ b
  close : Orbit F D P H Q b

lemma Pair.block_bound (a : Pair F D P H Q r b) (t u : ℝ) :
    ‖both F (block D.freq (channel D P) t u) - block H.freq (channel H Q) t u‖ ≤
      2*(2*multiplier*b*exp |t|) * envelopeR r u := by
  rw [block,block,map_mul,embed_star]
  exact square_change
    ((embed_norm _ _).trans (a.left_tail.row_bound a.pos a.left t u))
    (a.right_tail.row_bound a.pos a.right t u)
    (a.close.row_close a.nonneg a.left a.right a.real t u)

def bulkCost (r : ℝ) := 4*multiplier*(∫ u, envelopeR r u)

lemma bulkCost_nonneg (r : ℝ) : 0 ≤ bulkCost r :=
  mul_nonneg (mul_nonneg (by norm_num) multiplier_pos.le)
    (integral_nonneg (envelopeR_nonneg _))

lemma Pair.bulk_bound (a : Pair F D P H Q r b) (t : ℝ) :
    ‖both F (bulk D.freq (channel D P) t) - bulk H.freq (channel H Q) t‖ ≤
      bulkCost r * b * exp |t| := by
  refine (compare_integrals (both F) (block_int _ _ t) (block_int _ _ t)
    (envelopeR_int a.pos) (a.block_bound t)).trans_eq ?_
  unfold bulkCost
  ring

end Parent
end Gibbs
