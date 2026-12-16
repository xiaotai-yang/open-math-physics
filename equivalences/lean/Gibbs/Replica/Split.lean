import Gibbs.Double.Union
import Gibbs.Contraction.Commutant

/-! # Split two physical replicas into a paired region and its paired complement -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}

abbrev Twin (Q : Region d) := Bits Q × Bits Q

abbrev inclusion (i : I ⊆ Q) := tensorOp (localOp i) (localOp i)

def divide (i : I ⊆ Q) : Twin Q ≃ Twin I × Twin (Q\I) :=
  (Equiv.prodCongr (Gibbs.split i) (Gibbs.split i)).trans (Equiv.prodProdProdComm _ _ _ _)

lemma division (i : I ⊆ Q) (A : Op (Twin I)) (B : Op (Twin (Q\I))) :
    renameOp (divide i) (A ⊗ₖ B) =
      inclusion i A * inclusion (sdiff_subset : Q\I ⊆ Q) B := by
  induction A using tensor_induction with
  | zero => rw [zero_kronecker,map_zero,map_zero,Matrix.zero_mul]
  | add A C a b => rw [add_kronecker,map_add,map_add,Matrix.add_mul,a,b]
  | tensor X Y =>
    induction B using tensor_induction with
    | zero => rw [kronecker_zero,map_zero,map_zero,Matrix.mul_zero]
    | add A C a b => rw [kronecker_add,map_add,map_add,Matrix.mul_add,a,b]
    | tensor W Z =>
      have v : renameOp (divide i) ((X ⊗ₖ Y) ⊗ₖ (W ⊗ₖ Z)) =
          renameOp (Gibbs.split i) (X ⊗ₖ W) ⊗ₖ renameOp (Gibbs.split i) (Y ⊗ₖ Z) := by
        ext a b : 1
        exact mul_mul_mul_comm _ _ _ _
      rw [v,split_tensor,split_tensor,inclusion,inclusion,tensor_test,tensor_test,mul_kronecker_mul]

lemma divide_left (i : I ⊆ Q) (A : Op (Twin I)) :
    renameOp (divide i) (A ⊗ₖ (1:Op (Twin (Q\I)))) = inclusion i A := by
  rw [division,map_one,mul_one]

lemma divide_right (i : I ⊆ Q) (A : Op (Twin (Q\I))) :
    renameOp (divide i) ((1:Op (Twin I)) ⊗ₖ A) = inclusion (sdiff_subset : Q\I ⊆ Q) A := by
  rw [division,map_one,one_mul]

end Gibbs.Replica
