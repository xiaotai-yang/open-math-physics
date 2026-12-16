import Gibbs.Patch.Regions

/-! # Where a local unitary followed by a swap sends each input -/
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

lemma turn_region (i : I ⊆ Λ) (X : Op (Rep I × Rep I)) :
    turn Λ W (region i X) = region i (turn I W X) := by
  apply Remote.injective (shuffle (Bits Λ) (Bits Λ))
  have k : (flip Λ W).comp (sites i) = (sites i).comp (flip I W) := by
    ext A : 1
    exact exchange_sites _ _
  rw [align_switch,group_region,group_region,align_switch,
    ← StarAlgHom.comp_apply (both (flip Λ W)),← both_comp,k,both_comp]
  rfl

variable {V : Op (Rep Λ × Rep Λ)}
lemma move_region (i : I ⊆ Q) (q : Q ⊆ Λ) (k : Fixed (region q) V)
    (Z : Op (Rep I × Rep I)) :
    (exchangeOp Λ W * V) * region (i.trans q) Z =
      region (i.trans q) (turn I W Z) * (exchangeOp Λ W * V) := by
  rw [Matrix.mul_assoc,(nested_fixed i q k Z).eq,← Matrix.mul_assoc,turn_intertwines,
    turn_region,Matrix.mul_assoc]

lemma move_inside (i : I ⊆ Q) (q : Q ⊆ Λ) (k : Fixed (region q) V)
    (h : I ⊆ W) (Z : Op (Rep I)) :
    (exchangeOp Λ W * V) * oneSite (i.trans q) Z =
      otherSite (i.trans q) Z * (exchangeOp Λ W * V) := by
  have l := nested_fixed i q k (leftOp _ _ Z)
  rw [first_in] at l
  rw [Matrix.mul_assoc,l.eq,← Matrix.mul_assoc,turn_intertwines,exchanged _ h,Matrix.mul_assoc]

lemma move_none (i : I ⊆ Q) (q : Q ⊆ Λ) (k : Fixed (region q) V)
    (h : Disjoint I W) : Fixed (region (i.trans q)) (exchangeOp Λ W * V) :=
  fun Z => (switch_fixed _ h Z).mul_left (nested_fixed i q k Z)

end Patch
end Gibbs
