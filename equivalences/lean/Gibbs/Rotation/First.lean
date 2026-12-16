import Gibbs.Rotation.Events

/-! # Assign the first failed box in a test region -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {d z M r t : ℕ} {Λ I S W T P Q X Y : Region d} {p : Site d}
  {D : Layout d} {v : Vacuum D} {ρ : State (D.V Λ)}
  {i : I ⊆ Λ} {A B U V : Op (D.V Λ)} {δ ε η : ℝ}
  {b : Site d → Op (D.V Λ)}

/-- Inside I the earlier boxes T pass and the current core X fails. -/
def pick (v : Vacuum D) (Λ I T X : Region d) :=
  pass v Λ (I ∩ T) * miss v Λ (I ∩ X)

lemma pick_diff (v : Vacuum D) (Λ I T X : Region d) :
    pick v Λ I T X = pass v Λ (I ∩ T) - pass v Λ (I ∩ (T ∪ X)) := by
  rw [pick,miss,Matrix.mul_sub,mul_one,pass_mul,inter_union_distrib_left]

lemma pick_proj (v : Vacuum D) (Λ I T X : Region d) :
    Projection (pick v Λ I T X) :=
  joint_proj (pass_proj _ _ _) (miss_proj _ _ _)
    ((Commute.one_right _).sub_right (pass_commute v Λ _ _))

lemma pick_local (v : Vacuum D) (i : I ⊆ Λ) (T X : Region d) : Local D i (pick v Λ I T X) :=
  ((pass_local v (inter_subset_left.trans i)).up inter_subset_left i).mul
    ((miss_local v (inter_subset_left.trans i)).up inter_subset_left i)

lemma pick_embed (v : Vacuum D) (i : I ⊆ Λ) (T X : Region d) :
    D.incl i (pick v I I T X) = pick v Λ I T X := by
  rw [pick,pick,map_mul,pass_embed v i inter_subset_left,miss_embed v i inter_subset_left]

lemma pick_hit (v : Vacuum D) (Λ I T : Region d) (s : I ∩ X ⊆ Y) :
    pick v Λ I T X * miss v Λ Y = pick v Λ I T X := by
  rw [pick,Matrix.mul_assoc,miss_mul v Λ s]

lemma pick_zero (v : Vacuum D) (Λ I T : Region d) (h : Disjoint I X) :
    pick v Λ I T X = 0 := by
  rw [pick,disjoint_iff_inter_eq_empty.mp h,miss,pass_empty,sub_self,mul_zero]

lemma pick_restrict (v : Vacuum D) (Λ I S T X : Region d) (i : I ⊆ S) :
    pick v Λ S T X * pass v Λ (S \ I) = pick v Λ I T X * pass v Λ (S \ I) := by
  have h (Y : Region d) : (S ∩ Y) ∪ (S \ I) = (I ∩ Y) ∪ (S \ I) := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    specialize i (a := x)
    tauto
  rw [pick_diff,pick_diff,Matrix.sub_mul,Matrix.sub_mul,pass_mul,pass_mul,pass_mul,pass_mul,h,h]

lemma pick_pass (v : Vacuum D) (Λ I T X Y : Region d) :
    Commute (pick v Λ I T X) (pass v Λ Y) := by
  rw [pick_diff]
  exact (pass_commute _ _ _ _).sub_left (pass_commute _ _ _ _)

end Rotation
end Gibbs
