import Gibbs.Open3.ShortSplit
import Gibbs.Bicolor.Weights

/-!
# Defect checks, path selections and quantum marks on two colors

Only a vertex of the path outside the check set can carry a field flag.
The second color is reserved for the quantum mask.
-/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity Gibbs.Bicolor Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3
variable {d k n R L a c : ℕ} {Λ X Y A B D P T F G Ω : Region d}
  {U V : Flags d} {Z : Code Λ} {s t : Bits Λ} {x : Site d}

def flags (Ω : Region d) := Bicolor.join Ω Ω
def syndrome (P : Region d) (U : Flags d) := defects U \ P
def selected (P : Region d) (U : Flags d) := defects U ∩ P

lemma flags_iff : U ⊆ flags Ω ↔ cell U ⊆ Ω := by
  rw [cell_eq,union_subset_iff,flags]
  exact ⟨split_sub,fun h => by simpa only [join_pick] using
    (join_sub.mpr h : Bicolor.join (defects U) (mask U) ⊆ Bicolor.join Ω Ω)⟩

lemma flags_mono (s : A ⊆ B) : flags A ⊆ flags B := join_sub.mpr ⟨s,s⟩

lemma in_flags {v : Atom d} : v ∈ flags Ω ↔ loc v ∈ Ω := by
  rcases v with ⟨b,x⟩
  cases b <;> simp [flags,Bicolor.join,in_side,loc]

lemma syndrome_sub : syndrome P U ⊆ cell U := sdiff_subset.trans (pick_cell _ _)
lemma selected_sub : selected P U ⊆ cell U := inter_subset_left.trans (pick_cell _ _)
lemma mask_sub : mask U ⊆ cell U := pick_cell _ _

lemma syndrome_join (P : Region d) (U V : Flags d) :
    syndrome P (U ∪ V) = syndrome P U ∪ syndrome P V := by
  rw [syndrome,defects,pick_join,union_sdiff_distrib]; rfl

lemma selected_join (P : Region d) (U V : Flags d) :
    selected P (U ∪ V) = selected P U ∪ selected P V := by
  rw [selected,defects,pick_join,union_inter_distrib_right]; rfl

lemma mass_flags (P : Region d) (U : Flags d) :
    (syndrome P U).card + (selected P U).card + (mask U).card = U.card := by
  rw [syndrome,selected,card_sdiff_add_card_inter,Bicolor.count]

lemma cells_join (U V : Flags d) : cell (U ∪ V) = cell U ∪ cell V :=
  image_union _ _

lemma syndrome_make (v : Disjoint F P) (a : Y ⊆ P) (T : Region d) :
    syndrome P (Bicolor.join (F ∪ Y) T) = F := by
  rw [syndrome,pick_left,union_sdiff_distrib,sdiff_eq_self_of_disjoint v,
    sdiff_eq_empty_iff_subset.mpr a,union_empty]

lemma selected_make (v : Disjoint F P) (a : Y ⊆ P) (T : Region d) :
    selected P (Bicolor.join (F ∪ Y) T) = Y := by
  rw [selected,pick_left,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp v,
    inter_eq_left.mpr a,empty_union]

lemma joint_three {β : Type*} [AddCommMonoid β] (Ω P : Region d) (f : Flags d → β) :
    Dilute.Z f (flags Ω) =
      ∑ F ∈ (Ω \ P).powerset, ∑ T ∈ Ω.powerset, ∑ Y ∈ (Ω ∩ P).powerset,
        f (Bicolor.join (F ∪ Y) T) := by
  rw [flags,joint_sum]
  have q := Z_union (fun A => ∑ T ∈ Ω.powerset, f (Bicolor.join A T))
    (disjoint_sdiff_inter Ω P)
  rw [sdiff_union_inter,Dilute.Z] at q
  rw [q]
  exact sum_congr rfl fun _ _ => sum_comm

lemma flags_in (h : U ⊆ flags Ω) : cell U ⊆ Ω := flags_iff.mp h

lemma cell_sub_union (h : U ⊆ flags Ω) (i : V ⊆ flags Ω) : cell U ∪ cell V ⊆ Ω :=
  union_subset (flags_in h) (flags_in i)

end Gibbs.Open3
