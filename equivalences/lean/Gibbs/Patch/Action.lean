import Gibbs.Patch.Order

/-! # The exchange acts identically on physical sites and purifiers -/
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

abbrev turn (Λ W : Region d) := renameOp (switch Λ W)

lemma turn_twice (Z : Op (Rep Λ × Rep Λ)) : turn Λ W (turn Λ W Z) = Z := by
  ext x y : 1
  change Z ((switch Λ W).symm (switch Λ W x)) ((switch Λ W).symm (switch Λ W y)) = _
  simp

lemma align_left (Z : Op (Rep Λ)) :
    shuffle (Bits Λ) (Bits Λ) (leftOp (Rep Λ) (Rep Λ) Z) = both (left Λ) Z := by
  have t := (Both.commutes (left_right (Λ := Λ))).left Z
  rw [order] at t
  exact t

lemma align_right (Z : Op (Rep Λ)) :
    shuffle (Bits Λ) (Bits Λ) (rightOp (Rep Λ) (Rep Λ) Z) = both (right Λ) Z := by
  have t := (Both.commutes (left_right (Λ := Λ))).right Z
  rw [order] at t
  rw [right_test]
  exact t

lemma align_switch (Z : Op (Rep Λ × Rep Λ)) :
    shuffle (Bits Λ) (Bits Λ) (turn Λ W Z) =
      both (flip Λ W) (shuffle (Bits Λ) (Bits Λ) Z) := by
  have h : both (flip Λ W) = renameOp (Equiv.prodCongr (exchange Λ W) (exchange Λ W)) := by
    ext A : 1
    induction A using tensor_induction with
    | zero => simp
    | add A B i j => rw [map_add,map_add,i,j]
    | tensor X Y => rw [both,tensor_test]; rfl
  rw [h]
  rfl

lemma by_factors (u : I ⊆ Λ) {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op (Rep Λ)}
    (p : ∀ X, flip Λ W (f (localOp u X)) = g (localOp u X)) (Z : Op (Rep I)) :
    both (flip Λ W) (both f (sites u Z)) = both g (sites u Z) := by
  induction Z using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,map_add,map_add,i,j]
  | tensor X Y => simp only [both,sites,tensor_test,p]

end Patch
end Gibbs
