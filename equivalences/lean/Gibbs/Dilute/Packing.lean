import Gibbs.Dilute.Partition

/-! # Reindexing the exact finite sum by packed components -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

open scoped Classical
variable {β : Type*} [AddCommMonoid β]
def gas (G : Graph α) (w : Finset α → β) (P : Finset (Finset α)) :=
  if Packed G P then w (flat P) else 0

lemma gas_of (w : Finset α → β) {P : Finset (Finset α)} (p : Packed G P) :
    gas G w P = w (flat P) := if_pos p

lemma gas_off (w : Finset α → β) {P : Finset (Finset α)} (p : ¬Packed G P) :
    gas G w P = 0 := if_neg p

theorem Z_gas (G : Graph α) (w : Finset α → β) (S : Finset α) :
    Z (gas G w) (chunks G S) = Z w S := by
  simp only [Z,gas,← sum_filter]
  refine sum_bij' (fun P _ => flat P) (fun A _ => parts G A)
    (fun _ i => mem_powerset.mpr (flat_sub (mem_powerset.mp (mem_filter.mp i).1)))
    (fun _ j => mem_filter.mpr ⟨mem_powerset.mpr (parts_sub (mem_powerset.mp j)),packed G _⟩)
    (fun _ i => (mem_filter.mp i).2.parts_flat (mem_powerset.mp (mem_filter.mp i).1))
    (fun _ _ => flat_parts _ _) (fun _ _ => rfl)

lemma gas_empty (G : Graph α) (w : Finset α → β) : gas G w ∅ = w ∅ := by
  rw [gas_of _ (by simp [Packed] : Packed G ∅)]
  simp [flat]

variable {P Q : Finset (Finset α)}

omit [DecidableEq α] in
lemma Packed.shrink (h : Packed G P) (u : Q ⊆ P) : Packed G Q :=
  fun _ i _ j => h _ (u i) _ (u j)

lemma Packed.join (h : Packed G P) (k : Packed G Q)
    (u : ∀ A ∈ P, ∀ B ∈ Q, Remote G A B) : Packed G (P ∪ Q) := by
  intro A i B j e
  rcases mem_union.mp i with a|a <;> rcases mem_union.mp j with b|b
  · exact h _ a _ b e
  · exact u _ a _ b
  · exact (u _ b _ a).symm
  · exact k _ a _ b e

lemma flat_remote (u : ∀ A ∈ P, ∀ B ∈ Q, Remote G A B) :
    Remote G (flat P) (flat Q) := by
  intro x i y j
  obtain ⟨A,a,s⟩ := mem_flat.mp i
  obtain ⟨B,b,t⟩ := mem_flat.mp j
  exact u _ a _ b x s y t


end Gibbs.Dilute
