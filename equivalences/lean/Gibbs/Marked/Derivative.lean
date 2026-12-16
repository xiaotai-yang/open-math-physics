import Gibbs.Marked.Picture

/-! # Deriving the marked evolution on the full interval -/
noncomputable section
open Finset Gibbs.Mask Gibbs.Dilute Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.Marked
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D V H W : Op ι} {a b s t : ℝ}

lemma move_sum {κ : Type} (I : Finset κ) (V : κ → Op ι) (D : Op ι) (t : ℝ) :
    move D t (∑ i ∈ I, V i) = ∑ i ∈ I, move D t (V i) := by
  simp only [move,Finset.mul_sum,Finset.sum_mul]

lemma movement (D V : Op ι) (t : ℝ) :
    move D (t-1/2) V * frame D V t =
      time (t-1/2) D * (V * time t (-(D+V))) * time (1/2) D := by
  rw [move,frame,Matrix.mul_assoc _ _ (time (1/2) D)]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc (time (-(t-1/2)) D) (time (t-1/2) D),
    cancel,Matrix.one_mul]

lemma frame_deriv (D V : Op ι) (t : ℝ) :
    HasDerivAt (frame D V) (-(move D (t-1/2) V) * frame D V t) t := by
  have u : HasDerivAt (fun s => time (s-1/2) D) (time (t-1/2) D * D) t := by
    have a := (hasDerivAt_exp_smul_const D (t-1/2)).scomp t ((hasDerivAt_id' t).sub_const (1/2))
    rw [one_smul] at a
    exact a
  have v : HasDerivAt (fun s => time s (-(D+V))) (-(D+V) * time t (-(D+V))) t :=
    hasDerivAt_exp_smul_const' _ _
  rw [neg_mul,movement]
  have z := (u.mul v).mul_const (time (1/2) D)
  simp only [Matrix.mul_assoc,neg_mul,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add,
    ← sub_eq_add_neg,sub_add_eq_sub_sub,sub_self,zero_sub] at z ⊢
  exact z


end Gibbs.Marked
