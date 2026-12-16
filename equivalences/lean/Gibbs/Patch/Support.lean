import Gibbs.Patch.Alignment

/-! # Commutation on a union from commutation with its parts -/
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
variable {Z : Op (Rep Λ)}

lemma sub_fixed (i : I ⊆ S) (s : S ⊆ Λ) (h : Fixed (sites s) Z) :
    Fixed (sites (i.trans s)) Z := by
  intro X
  rw [← sites_trans i s]
  exact h _

lemma split_fixed (i : I ⊆ U) (u : U ⊆ Λ)
    (k : Fixed (sites (i.trans u)) Z)
    (v : Fixed (sites ((sdiff_subset : U \ I ⊆ U).trans u)) Z) :
    Fixed (sites u) Z := by
  let e := separate i sdiff_subset (sdiff_disjoint (s := I) (t := U)).symm
  intro X
  obtain ⟨Y,rfl⟩ := onto e.joint (paired_split (Gibbs.split i)) X
  induction Y using tensor_induction with
  | zero => rw [map_zero,map_zero]; exact Commute.zero_right _
  | add A B h j => rw [map_add,map_add];exact h.add_right j
  | tensor A B =>
    rw [e.test,map_mul,← StarAlgHom.comp_apply (sites u),sites_trans,
      ← StarAlgHom.comp_apply (sites u),sites_trans]
    exact (k A).mul_right (v B)

lemma union_fixed (i : I ⊆ Λ) (t : T ⊆ Λ) (k : Fixed (sites i) Z)
    (v : Fixed (sites t) Z) : Fixed (sites (union_subset i t)) Z := by
  apply split_fixed (subset_union_left : I ⊆ I ∪ T) _ k
  have q : (I ∪ T) \ I ⊆ T := by rw [union_sdiff_left]; exact sdiff_subset
  exact sub_fixed q t v

lemma support_of_fixed (i : I ⊆ Λ)
    (h : Fixed (sites (sdiff_subset : Λ \ I ⊆ Λ)) Z) :
    ∃ X, sites i X = Z :=
  place (separate i sdiff_subset sdiff_disjoint.symm) (paired_split (Gibbs.split i)) h

lemma one_nested (i : I ⊆ T) (t : T ⊆ Λ) (X : Op (Rep I)) :
    oneSite t (sites i X) = oneSite (i.trans t) X := by
  rw [oneSite,oneSite,StarAlgHom.comp_apply,StarAlgHom.comp_apply,
    ← StarAlgHom.comp_apply (sites t),sites_trans]

end Patch
end Gibbs
