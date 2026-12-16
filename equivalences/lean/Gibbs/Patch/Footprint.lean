import Gibbs.Patch.Action

/-! # Exact action of the exchange on inside and outside registers -/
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

abbrev oneSite (i : I ⊆ Λ) := (leftOp (Rep Λ) (Rep Λ)).comp (sites i)
abbrev otherSite (i : I ⊆ Λ) := (rightOp (Rep Λ) (Rep Λ)).comp (sites i)
abbrev region (i : I ⊆ Λ) := tensorOp (sites i) (sites i)

lemma fixedLeft (i : I ⊆ Λ) (h : Disjoint I W) (Z : Op (Rep I)) :
    turn Λ W (oneSite i Z) = oneSite i Z := by
  apply Remote.injective (shuffle (Bits Λ) (Bits Λ))
  rw [align_switch,StarAlgHom.comp_apply,align_left]
  apply by_factors
  intro X
  rw [← left_local,exchange_local i h]

lemma fixedRight (i : I ⊆ Λ) (h : Disjoint I W) (Z : Op (Rep I)) :
    turn Λ W (otherSite i Z) = otherSite i Z := by
  apply Remote.injective (shuffle (Bits Λ) (Bits Λ))
  rw [align_switch,StarAlgHom.comp_apply,align_right]
  apply by_factors
  intro X
  rw [← right_local,exchange_local i h]

lemma exchanged (i : I ⊆ Λ) (h : I ⊆ W) (Z : Op (Rep I)) :
    turn Λ W (oneSite i Z) = otherSite i Z := by
  apply Remote.injective (shuffle (Bits Λ) (Bits Λ))
  rw [align_switch,StarAlgHom.comp_apply,StarAlgHom.comp_apply,align_left,align_right]
  apply by_factors
  intro X
  rw [← left_local,← right_local,exchange_sites,left_on h]

lemma region_tensor (i : I ⊆ Λ) (A B : Op (Rep I)) :
    region i (A ⊗ₖ B) = oneSite i A * otherSite i B := (same_pair (sites i) (sites i)).test A B

lemma unmoved (i : I ⊆ Λ) (h : Disjoint I W) (Z : Op (Rep I × Rep I)) :
    turn Λ W (region i Z) = region i Z := by
  induction Z using tensor_induction with
  | zero => simp
  | add A B r s => rw [map_add,map_add,r,s]
  | tensor X Y => rw [region_tensor,map_mul,fixedLeft i h,fixedRight i h]

end Patch
end Gibbs
