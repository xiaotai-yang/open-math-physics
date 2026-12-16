import Gibbs.Grid.Track

/-! # Only boxes meeting the original test can enter a layer -/
noncomputable section
open Finset
namespace Gibbs
namespace Grid
variable {d r s z k M : ℕ} {Λ X Y I S P Q : Region d} {x y p q : Site d}

def zone (Λ : Region d) (z : ℕ) (P Y : Region d) :=
  Y ∪ (touches Λ z P Y).biUnion (wide Λ z)

lemma zone_sub (a : Y ⊆ Λ) : zone Λ z P Y ⊆ hood Λ Y (6*z) := by
  intro x i
  rcases mem_union.mp i with b|b
  · exact sub_hood a b
  obtain ⟨p,g,h⟩ := mem_biUnion.mp b
  obtain ⟨y,v,w⟩ := not_disjoint_iff.mp (mem_filter.mp g).2
  exact mem_hood.mpr ⟨wide_sub h,y,v,wide_small y w x h⟩

lemma zone_mono (a : Q ⊆ P) : zone Λ z Q Y ⊆ zone Λ z P Y := by
  apply union_subset_union (Subset.refl _)
  exact biUnion_subset_biUnion_of_subset_left _ (filter_subset_filter _ a)

lemma zone_id : zone Λ z ∅ Y = Y := by simp [zone,touches]

lemma Separate.fewer (j : Separate Λ z (insert p P)) (g : p ∉ P)
    (m : S ⊆ Y ∪ wide Λ z p) :
    Grid.touches Λ z P S ⊆ Grid.touches Λ z P Y := by
  intro q i
  obtain ⟨u,v⟩ := mem_filter.mp i
  obtain ⟨x,b,c⟩ := not_disjoint_iff.mp v
  refine mem_filter.mpr ⟨u,not_disjoint_iff.mpr ⟨x,?_,c⟩⟩
  rcases mem_union.mp (m b) with t|t
  · exact t
  have e : p ≠ q := by rintro rfl; exact g u
  exact (disjoint_left.mp (j p (mem_insert_self _ _) q (mem_insert_of_mem u) e) t c).elim

lemma Separate.cone (j : Separate Λ z (insert p P)) (g : p ∉ P)
    (b : ¬Disjoint Y (wide Λ z p)) (m : S ⊆ Y ∪ wide Λ z p) :
    zone Λ z P S ⊆ zone Λ z (insert p P) Y ∧
    (touches Λ z P S).card + 1 ≤ (touches Λ z (insert p P) Y).card := by
  have a := j.fewer g m
  have k : touches Λ z P S ⊆ touches Λ z (insert p P) Y :=
    a.trans (filter_subset_filter _ (subset_insert _ _))
  have t : p ∈ touches Λ z (insert p P) Y := mem_filter.mpr ⟨mem_insert_self _ _,b⟩
  refine ⟨?_,card_lt_card ((ssubset_iff_of_subset k).mpr
    ⟨p,t,fun u => g (mem_filter.mp u).1⟩)⟩
  apply union_subset
  · intro x i
    rcases mem_union.mp (m i) with f|f
    · exact mem_union_left _ f
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,t,f⟩)
  exact Subset.trans (biUnion_subset_biUnion_of_subset_left _ k) subset_union_right

end Grid
end Gibbs
