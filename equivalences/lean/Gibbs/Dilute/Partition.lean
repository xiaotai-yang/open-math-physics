import Gibbs.Dilute.Split

/-! # The partition into maximal connected sets -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

open scoped Classical
def chunks (G : Graph α) (S : Finset α) := S.powerset.filter (Linked G)
def parts (G : Graph α) (S : Finset α) := S.powerset.filter (Piece G S)
def flat (U : Finset (Finset α)) := U.biUnion id
def Packed (G : Graph α) (U : Finset (Finset α)) :=
  ∀ A ∈ U, ∀ B ∈ U, A ≠ B → Remote G A B

omit [DecidableEq α] in
lemma mem_chunks : C ∈ chunks G S ↔ C ⊆ S ∧ Linked G C := by
  simp only [chunks,mem_filter,mem_powerset]

omit [DecidableEq α] in
lemma mem_parts : C ∈ parts G S ↔ Piece G S C :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩

omit [DecidableEq α] in
lemma parts_sub (t : T ⊆ S) : parts G T ⊆ chunks G S :=
  fun _ i => mem_chunks.mpr ⟨(mem_parts.mp i).1.trans t,(mem_parts.mp i).2.2⟩

lemma packed (G : Graph α) (S : Finset α) : Packed G (parts G S) := by
  intro A i B j e x a y b g
  have l := mem_parts.mp i
  have r := mem_parts.mp j
  exact e (l.unique r (l.2.1 x a y (r.1 b) g) b)

variable {P Q : Finset (Finset α)}

lemma mem_flat : x ∈ flat P ↔ ∃ A ∈ P, x ∈ A := mem_biUnion

lemma flat_mono (s : P ⊆ Q) : flat P ⊆ flat Q := by
  intro x i
  obtain ⟨A,j,a⟩ := mem_flat.mp i
  exact mem_flat.mpr ⟨A,s j,a⟩

lemma flat_sub (s : P ⊆ chunks G S) : flat P ⊆ S := by
  intro x i
  obtain ⟨A,j,a⟩ := mem_flat.mp i
  exact (mem_chunks.mp (s j)).1 a

@[simp] lemma flat_parts (G : Graph α) (S : Finset α) : flat (parts G S) = S := by
  refine Subset.antisymm (flat_sub (parts_sub (Subset.refl _))) ?_
  intro x i
  obtain ⟨A,l,k⟩ := piece G i
  exact mem_flat.mpr ⟨A,mem_parts.mpr l,k⟩

lemma Packed.piece (p : Packed G P) (h : P ⊆ chunks G S) (i : A ∈ P) :
    Piece G (flat P) A := by
  refine ⟨fun _ a => mem_flat.mpr ⟨A,i,a⟩,?_,(mem_chunks.mp (h i)).2⟩
  intro x a y b r
  obtain ⟨B,j,g⟩ := mem_flat.mp b
  have e : A = B := Classical.byContradiction fun n => p _ i _ j n x a y g r
  exact e.symm ▸ g

lemma Packed.parts_flat (p : Packed G P) (h : P ⊆ chunks G S) : parts G (flat P) = P := by
  refine Subset.antisymm ?_ (fun _ i => mem_parts.mpr (p.piece h i))
  intro A i
  have t := mem_parts.mp i
  obtain ⟨x,a⟩ := t.2.2.1
  obtain ⟨B,j,b⟩ := mem_flat.mp (t.1 a)
  rwa [t.unique (p.piece h j) a b]

lemma Packed.count (p : Packed G P) : (flat P).card = ∑ A ∈ P, A.card :=
  card_biUnion (fun _ i _ j e => (p _ i _ j e).disjoint)

lemma flat_join (P Q : Finset (Finset α)) : flat (P ∪ Q) = flat P ∪ flat Q :=
  union_biUnion


end Gibbs.Dilute
