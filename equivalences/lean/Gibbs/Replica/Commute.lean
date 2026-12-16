import Gibbs.Replica.Split

/-! # The full commutant of a paired subregion -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}

lemma rename_back (p : κ ≃ μ) (X : Op μ) : renameOp p.symm (renameOp p X) = X := by
  ext a b : 1
  exact congrArg₂ X (p.apply_symm_apply a) (p.apply_symm_apply b)

lemma transposed (X : Op μ) (Y : Op κ) :
    renameOp (Equiv.prodComm κ μ) (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext a b : 1
  exact mul_comm _ _

lemma drop_left {W : Op (μ × κ)} (h : ∀ A : Op μ, Commute W (A ⊗ₖ (1:Op κ))) :
    ∃ B, W = (1:Op μ) ⊗ₖ B := by
  let p := Equiv.prodComm κ μ
  have e (A : Op μ) : Commute (renameOp p W) ((1:Op κ) ⊗ₖ A) := by
    rw [← transposed]
    exact (h A).map _
  obtain ⟨X,k⟩ := Contraction.drop_register e
  refine ⟨X,?_⟩
  rw [← rename_back p W,k]
  exact transposed _ _

lemma paired_outside (i : I ⊆ Q) {B : Op (Twin Q)} (h : ∀ A, Commute B (inclusion i A)) :
    ∃ C, B = inclusion (sdiff_subset : Q\I ⊆ Q) C := by
  have e (A : Op (Twin I)) :
      Commute (renameOp (divide i).symm B) (A ⊗ₖ (1:Op (Twin (Q\I)))) := by
    have k := (h A).map (renameOp (divide i).symm)
    rwa [← divide_left,rename_back] at k
  obtain ⟨C,k⟩ := drop_left e
  refine ⟨C,?_⟩
  have y := congrArg (renameOp (divide i)) k
  rwa [divide_right,show renameOp (divide i) (renameOp (divide i).symm B) = B from
    rename_back (divide i).symm B] at y

end Gibbs.Replica
