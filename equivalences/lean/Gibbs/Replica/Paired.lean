import Gibbs.Replica.Commute

/-! # The joint observable algebra of two disjoint copies -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

open Double Remote
variable {d R r s m n : ℕ} {Λ I Q T U : Region d} {J K c δ ε : ℝ}
  {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  {H : Sample d} {F : Family d}
variable {g₁ g₂ : Op (Bits Λ) →⋆ₐ[ℂ] Op μ} (v : Together g₁ g₂)

def see (i : I ⊆ Λ) := (show Together (g₁.comp (localOp i)) (g₂.comp (localOp i))
  from fun _ _ => v _ _).joint

lemma see_test (i : I ⊆ Λ) (A B : Op (Bits I)) :
    see v i (A ⊗ₖ B) = g₁ (localOp i A) * g₂ (localOp i B) := Together.test _ _ _

lemma see_left (i : I ⊆ Λ) (A : Op (Bits I)) :
    see v i (leftOp _ _ A) = g₁ (localOp i A) := Together.left _ _

lemma see_right (i : I ⊆ Λ) (A : Op (Bits I)) :
    see v i (rightOp _ _ A) = g₂ (localOp i A) := by
  rw [right_test,see_test,map_one,map_one,one_mul]

lemma see_sub (i : I ⊆ Q) (q : Q ⊆ Λ) :
    (see v q).comp (inclusion i) = see v (i.trans q) := by
  ext A : 1
  induction A using tensor_induction with
  | zero => rw [map_zero,map_zero]
  | add A B a b => rw [map_add,map_add,a,b]
  | tensor X Y =>
    rw [StarAlgHom.comp_apply,inclusion,tensor_test,see_test,see_test,localOp_trans,localOp_trans]

lemma see_off (i : I ⊆ Λ) {B : Op μ} (a : ∀ X, Commute B (g₁ (localOp i X)))
    (b : ∀ X, Commute B (g₂ (localOp i X))) (Y : Op (Twin I)) :
    Commute B (see v i Y) := by
  induction Y using tensor_induction with
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add A D x y => rw [map_add]; exact x.add_right y
  | tensor X Y => rw [see_test]; exact (a X).mul_right (b Y)

end Gibbs.Replica
