import Gibbs.Patch.Switch

/-! # Regions containing both replicas and both purifying copies -/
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

lemma first_in (i : I ⊆ Λ) (X : Op (Rep I)) :
    region i (leftOp (Rep I) (Rep I) X) = oneSite i X := Together.left (same_pair _ _) _

lemma other_in (i : I ⊆ Λ) (X : Op (Rep I)) :
    region i (rightOp (Rep I) (Rep I) X) = otherSite i X := by
  rw [right_test]
  exact Together.right (same_pair (sites i) (sites i)) _

lemma two_regions (i : I ⊆ T) (t : T ⊆ Λ) :
    (region t).comp (region i) = region (i.trans t) := by
  ext X : 1
  induction X using tensor_induction with
  | zero => simp
  | add A B k l => rw [map_add,map_add,k,l]
  | tensor A B =>
    rw [StarAlgHom.comp_apply,region,region,region,tensor_test,tensor_test,tensor_test,← sites_trans i t]
    rfl

lemma nested_fixed {V : Op (Rep Λ × Rep Λ)} (i : I ⊆ T) (t : T ⊆ Λ)
    (h : Fixed (region t) V) : Fixed (region (i.trans t)) V := by
  rw [← two_regions i t]
  exact fun X => h _

lemma region_commute (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T) :
    Together (region i) (region t) := Both.commutes (separate i t h)

lemma group_region (i : I ⊆ Λ) (X : Op (Rep I × Rep I)) :
    shuffle (Bits Λ) (Bits Λ) (region i X) =
      both (sites i) (shuffle (Bits I) (Bits I) X) := by
  induction X using tensor_induction with
  | zero => simp
  | add A B u v => rw [map_add,map_add,map_add,map_add,u,v]
  | tensor A B =>
    rw [region_tensor,map_mul,oneSite,otherSite,StarAlgHom.comp_apply,
      StarAlgHom.comp_apply,align_left,align_right,← StarAlgHom.comp_apply,
      ← StarAlgHom.comp_apply]
    have x : (both (left Λ)).comp (sites i) = (both (sites i)).comp (both (left I)) := by
      rw [sites,← both_comp,← both_comp]
      congr 1
      ext A : 1
      exact (left_local i A).symm
    have y : (both (right Λ)).comp (sites i) = (both (sites i)).comp (both (right I)) := by
      rw [sites,← both_comp,← both_comp]
      congr 1
      ext A : 1
      exact (right_local i A).symm
    rw [x,y,StarAlgHom.comp_apply,StarAlgHom.comp_apply,← map_mul,← align_left,← align_right,
      ← map_mul,left_test,right_test,← mul_kronecker_mul,mul_one,one_mul]

end Patch
end Gibbs
