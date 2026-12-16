import Gibbs.Contraction.Register

/-! # A fair classical flag testing the difference of two Gibbs expectations -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
namespace Flag
variable {α : Type*} [Fintype α] [DecidableEq α] (r : α ≃ μ ⊕ κ)
  (D : Energy (ι × μ)) (K : Energy (ι × κ))

variable [Nonempty ι] [Nonempty μ] [Nonempty κ] [Nonempty α]

def joint := (combine D K).relabel (distribute ι r)

omit [Nonempty μ] [Nonempty α] in
lemma joint_mat :
    (joint r D K).mat =
      renameOp (distribute ι r) (both (offset D) (offset K)) := by
  rw [joint,Energy.relabel_mat,combine_mat]
  rfl

omit [Nonempty ι] in
lemma shift_comm {X Y : Op ι} {H : Energy ι} (h : Commute (H.mat-X) Y) :
    Commute (offset H-X) Y := by
  rw [offset,add_sub_right_comm]
  exact h.add_left ((Commute.one_left _).smul_left _)

omit [Nonempty μ] [Nonempty α] in
lemma joint_comm {X Y : Op ι}
    (h : Commute (D.mat - leftOp ι μ X) (leftOp ι μ Y))
    (k : Commute (K.mat - leftOp ι κ X) (leftOp ι κ Y)) :
    Commute ((joint r D K).mat - leftOp ι α X) (leftOp ι α Y) := by
  rw [joint_mat,same r X,same r Y,← map_sub,both_sub]
  apply Commute.map
  rw [Commute,SemiconjBy,both_mul,both_mul,(shift_comm h).eq,(shift_comm k).eq]



lemma average (A : Op (ι × μ)) (B : Op (ι × κ)) :
    (joint r D K).gibbs.mean (renameOp (distribute ι r) (both A B)) =
      (D.gibbs.mean A + K.gibbs.mean B)/2 := by
  rw [joint,Energy.relabel_gibbs]
  apply ((combine D K).gibbs.relabel_mean (distribute ι r) (both A B)).trans
  rw [State.mean,combine_gibbs,both_mul,both_trace,Matrix.smul_mul,Matrix.smul_mul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,State.mean,State.mean]
  ring

lemma joint_mean (X : Op ι) :
    (joint r D K).gibbs.mean (leftOp ι α X) =
      (D.gibbs.mean (leftOp ι μ X) + K.gibbs.mean (leftOp ι κ X))/2 := by
  rw [same r,average]

lemma joint_sign (X : Op ι) :
    (joint r D K).gibbs.mean (((1:Op ι) ⊗ₖ marker r) * leftOp ι α X) =
      (D.gibbs.mean (leftOp ι μ X) - K.gibbs.mean (leftOp ι κ X))/2 := by
  rw [register,same r,← map_mul,mark,both_mul,one_mul,neg_mul,one_mul,average,State.mean_neg,
    sub_eq_add_neg]

end Flag
end Contraction
end Gibbs
