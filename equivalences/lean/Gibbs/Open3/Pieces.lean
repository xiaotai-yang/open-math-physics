import Gibbs.Dilute.Packing
import Gibbs.Parity.Split

/-! # Separating the defects into independently admissible components -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Parity
open scoped Classical symmDiff
namespace Gibbs.Open3
variable {α : Type} [DecidableEq α] {G : Graph α} {A B F : Finset α}
  {P Q : Finset (Finset α)}

lemma remote_parts (r : Remote G A B) :
    parts G (A ∪ B) = parts G A ∪ parts G B := by
  have h := (packed G A).join (packed G B) (fun _ i _ j =>
    r.shrink (mem_parts.mp i).1 (mem_parts.mp j).1)
  simpa only [flat_join,flat_parts] using
    h.parts_flat (union_subset (parts_sub subset_union_left) (parts_sub subset_union_right) :
      parts G A ∪ parts G B ⊆ chunks G (A ∪ B))

def Every (G : Graph α) (good : Finset α → Prop) (F : Finset α) :=
  ∀ C ∈ parts G F, good C

variable {good : Finset α → Prop}

lemma every_union (r : Remote G A B) :
    Every G good (A ∪ B) ↔ Every G good A ∧ Every G good B := by
  simp only [Every,remote_parts r,forall_mem_union]

lemma Every.closed (h : Every G good F) (i : A ⊆ F) (k : Closed G F A) :
    Every G good A := by
  rw [← union_sdiff_of_subset i] at h
  exact ((every_union k.remote).mp h).1

lemma Every.rest (h : Every G good F) (k : Closed G F A) :
    Every G good (F \ A) := h.closed sdiff_subset k.complement

lemma Every.flat (u : P ⊆ chunks G F) (h : Packed G P) :
    Every G good (flat P) ↔ ∀ C ∈ P, good C := by
  rw [Every,h.parts_flat u]

lemma packed_insert {C : Finset α} (h : Packed G (insert C P)) (i : C ∉ P) :
    Remote G C (flat P) := by
  intro x j y t
  obtain ⟨B,a,b⟩ := mem_flat.mp t
  exact h _ (mem_insert_self _ _) _ (mem_insert_of_mem a) (fun e => i (e.symm ▸ a)) _ j _ b

def chooseParts (G : Graph α) (good : Finset α → Prop) (F : Finset α) :=
  (parts G F).filter good

lemma partition_parts (G : Graph α) (good : Finset α → Prop) (F : Finset α) :
    flat (chooseParts G good F) ∪ flat (chooseParts G (fun C => ¬ good C) F) = F := by
  rw [← flat_join,chooseParts,chooseParts,filter_union_filter_not_eq,flat_parts]

lemma separated_parts (G : Graph α) (good : Finset α → Prop) (F : Finset α) :
    Remote G (flat (chooseParts G good F)) (flat (chooseParts G (fun C => ¬ good C) F)) := by
  apply flat_remote
  intro A i B j
  obtain ⟨a,b⟩ := mem_filter.mp i
  obtain ⟨c,e⟩ : B ∈ parts G F ∧ ¬ good B := by simpa only [chooseParts,mem_filter] using j
  exact packed G F _ a _ c fun l => e (l ▸ b)

lemma chosen_good (G : Graph α) (good : Finset α → Prop) (F : Finset α) :
    Every G good (flat (chooseParts G good F)) := by
  have i : chooseParts G good F ⊆ parts G F := filter_subset _ _
  exact (Every.flat (i.trans (parts_sub (Subset.refl F))) ((packed G F).shrink i)).mpr
    (fun _ h => (mem_filter.mp h).2)

end Gibbs.Open3
