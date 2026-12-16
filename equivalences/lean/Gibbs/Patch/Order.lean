import Gibbs.Patch.Vector

/-! # Group each physical replica with its own purifying copy -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

def group (Λ : Region d) : (Rep Λ × Rep Λ) ≃ (Rep Λ × Rep Λ) :=
  Equiv.prodProdProdComm _ _ _ _

lemma joint_id :
    (left_right (Λ := Λ)).joint = StarAlgHom.id ℂ (Op (Rep Λ)) := by
  ext A : 1
  induction A using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,i,j]
  | tensor X Y => rw [Together.test,left,right,left_test,right_test,← mul_kronecker_mul,
      one_mul,mul_one,id_embed]

lemma order : (Both.commutes (left_right (Λ := Λ))).joint = renameOp (group Λ).symm := by
  rw [both_shuffle left_right,joint_id,both,tensor_id]
  rfl

abbrev vector (H : Sample d) (D : Energy (Rep H.sites)) := joined (H := H) D left_right

lemma vector_mat (H : Sample d) (D : Energy (Rep H.sites)) :
    (vector H D).mat = ((purification D.gibbs).relabel (group H.sites)).mat := by
  apply mean_mat
  intro A
  rw [vector,joined,State.onAlgebra_mean,order,relabel_back]

lemma vector_pure (H : Sample d) (D : Energy (Rep H.sites)) : Pure (vector H D) :=
  pass_pure (pure_relabel (pure_purification _) _) (vector_mat H D).symm

def switch (Λ W : Region d) : (Rep Λ × Rep Λ) ≃ (Rep Λ × Rep Λ) :=
  ((group Λ).trans (Equiv.prodCongr (exchange Λ W) (exchange Λ W))).trans (group Λ).symm

lemma vector_swap (H : Sample d) (D : Energy (Rep H.sites)) (W : Region d) :
    (vector H (D.relabel (exchange _ W))).mat =
      ((vector H D).relabel (switch H.sites W)).mat := by
  rw [vector_mat,State.relabel_mat,Energy.relabel_gibbs,relabel_doubled,
    State.relabel_mat,State.relabel_mat,vector_mat,State.relabel_mat,
    submatrix_submatrix,submatrix_submatrix]
  rfl

end Patch
end Gibbs
