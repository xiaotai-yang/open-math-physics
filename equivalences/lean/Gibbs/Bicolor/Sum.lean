import Gibbs.Bicolor.Sites

/-! # The joint occupation sum and its two projections -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}
variable {U V P Q : Flags d} {x y : Site d}

@[simp] lemma pick_nil (b : Bool) : pick b (∅ : Flags d) = ∅ := by simp [pick]

lemma pick_join (b : Bool) (U V : Flags d) : pick b (U ∪ V) = pick b U ∪ pick b V := by
  ext x; simp only [in_pick,mem_union]

lemma count (U : Flags d) : U.card = (defects U).card + (mask U).card :=
  (congrArg card (join_pick U).symm).trans (join_count _ _)

theorem joint_sum {β : Type*} [AddCommMonoid β] (X Y : Region d) (f : Flags d → β) :
    Z f (join X Y) = ∑ A ∈ X.powerset, ∑ B ∈ Y.powerset, f (join A B) := by
  rw [Z,← sum_product']
  exact sum_bij' (fun U _ => (defects U,mask U)) (fun p _ => join p.1 p.2)
    (fun _ i => mem_product.mpr ⟨mem_powerset.mpr (split_sub (mem_powerset.mp i)).1,
      mem_powerset.mpr (split_sub (mem_powerset.mp i)).2⟩)
    (fun _ i => mem_powerset.mpr (join_sub.mpr
      ⟨mem_powerset.mp (mem_product.mp i).1,mem_powerset.mp (mem_product.mp i).2⟩))
    (fun _ _ => join_pick _) (fun _ _ => Prod.ext (pick_left _ _) (pick_right _ _))
    (fun _ _ => congrArg f (join_pick _).symm)

theorem sparse (U : Flags d) : Sparse loc U := by
  intro x
  have h : (U.filter (fun i => loc i = x)) ⊆ join {x} {x} := by
    rintro ⟨b,y⟩ i
    have e : y = x := (mem_filter.mp i).2
    cases b <;> simp [join,in_side,e]
  exact (card_le_card h).trans (by simp [join_count])

lemma preimage (u : x ∈ cell U) : ∃ i ∈ U, loc i = x := mem_image.mp u

lemma lifting (h : Linked (grid id R) A) (g : A ⊆ cell U) (a : x ∈ A) :
    ∃ P, Piece (grid loc R) U P ∧ A ⊆ cell P := by
  obtain ⟨i,j,rfl⟩ := preimage (g a)
  obtain ⟨P,k,w⟩ := piece (grid loc R) j
  refine ⟨P,k,h.sub ?_ ⟨_,mem_inter.mpr ⟨a,mem_image_of_mem _ w⟩⟩⟩
  intro v l y n r
  obtain ⟨s,p,rfl⟩ := preimage l
  obtain ⟨t,q,rfl⟩ := preimage (g n)
  exact mem_image_of_mem loc (k.2.1 s p t q r)


end Gibbs.Bicolor
