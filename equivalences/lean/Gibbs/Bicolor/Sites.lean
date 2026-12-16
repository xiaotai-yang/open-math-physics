import Gibbs.Parity.Exchange
import Gibbs.Polymer.Observations

/-! # Pairing a defect subset and a mark subset -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer Gibbs.Parity
open scoped Classical
namespace Gibbs.Bicolor
variable {d R k L : ℕ} {Λ X Y A B C T : Region d} {b : Bool}

abbrev Atom (d : ℕ) := Bool × Site d
abbrev Flags (d : ℕ) := Finset (Atom d)
abbrev loc : Atom d → Site d := Prod.snd
def side (b : Bool) (X : Region d) : Flags d := X.image (Prod.mk b)
def cell (U : Flags d) := U.image loc
def join (A B : Region d) := side false A ∪ side true B
def pick (b : Bool) (U : Flags d) := (U.filter (fun p => p.1 = b)).image loc
abbrev mask (U : Flags d) := pick true U
abbrev defects (U : Flags d) := pick false U

variable {U V : Flags d} {x : Site d}

lemma in_side {p : Atom d} : p ∈ side b X ↔ p.1 = b ∧ p.2 ∈ X := by
  rcases p with ⟨a,y⟩
  simp [side,eq_comm,and_comm]

@[simp] lemma in_pick : x ∈ pick b U ↔ (b,x) ∈ U := by
  refine ⟨?_,fun i => mem_image.mpr ⟨_,mem_filter.mpr ⟨i,rfl⟩,rfl⟩⟩
  intro h
  obtain ⟨⟨a,y⟩,i,e⟩ := mem_image.mp h
  obtain ⟨j,k⟩ := mem_filter.mp i
  exact (show (a,y) = (b,x) from Prod.ext k e) ▸ j

@[simp] lemma pick_left (A B : Region d) : defects (join A B) = A := by
  ext x; simp [defects,join,in_side]

@[simp] lemma pick_right (A B : Region d) : mask (join A B) = B := by
  ext x; simp [mask,join,in_side]

@[simp] lemma join_pick (U : Flags d) : join (defects U) (mask U) = U := by
  ext ⟨b,x⟩; cases b <;> simp [join,defects,mask,in_side]

lemma join_sub : join A B ⊆ join X Y ↔ A ⊆ X ∧ B ⊆ Y := by
  refine ⟨fun u => ⟨?_,?_⟩,?_⟩
  · intro x i
    simpa [join,in_side] using u (show (false,x) ∈ join A B from by simp [join,in_side,i])
  · intro x i
    simpa [join,in_side] using u (show (true,x) ∈ join A B from by simp [join,in_side,i])
  · rintro ⟨a,b⟩
    exact union_subset_union (image_mono _ a) (image_mono _ b)

lemma split_sub (u : U ⊆ join X Y) : defects U ⊆ X ∧ mask U ⊆ Y :=
  join_sub.mp (by rwa [join_pick])

lemma pick_cell (b : Bool) (U : Flags d) : pick b U ⊆ cell U := image_mono _ (filter_subset _ _)

lemma cell_eq (U : Flags d) : cell U = defects U ∪ mask U := by
  refine Subset.antisymm ?_ (union_subset (pick_cell _ _) (pick_cell _ _))
  intro x i
  obtain ⟨⟨b,y⟩,j,e⟩ := mem_image.mp i
  rw [← e]
  cases b
  · exact mem_union_left _ (in_pick.mpr j)
  · exact mem_union_right _ (in_pick.mpr j)

lemma cell_sub (u : U ⊆ join X Λ) (x : X ⊆ Λ) : cell U ⊆ Λ := by
  rw [cell_eq]
  exact union_subset ((split_sub u).1.trans x) (split_sub u).2

lemma side_count (b : Bool) (X : Region d) : (side b X).card = X.card :=
  card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)

lemma join_count (X Y : Region d) : (join X Y).card = X.card + Y.card := by
  have g : Disjoint (side false X) (side true Y) := by
    refine disjoint_left.mpr fun p i j => ?_
    exact Bool.false_ne_true ((in_side.mp i).1.symm.trans (in_side.mp j).1)
  rw [join,card_union_of_disjoint g,side_count,side_count]


end Gibbs.Bicolor
