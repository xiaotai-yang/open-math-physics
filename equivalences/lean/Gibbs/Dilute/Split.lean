import Gibbs.Dilute.Factor

/-! # Peeling a point from a connected support -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

lemma Linked.next (l : Linked G C) (i : x ∈ C) (j : y ∈ C) (d : y ≠ x) :
    ∃ A ⊆ C.erase x, Linked G A ∧ y ∈ A ∧ ∃ z ∈ A, G.edge x z := by
  obtain ⟨A,⟨v,k,a⟩,w⟩ := piece G (mem_erase.mpr ⟨d,j⟩)
  refine ⟨A,v,a,w,?_⟩
  by_contra! h
  have r : Closed G C A := by
    intro z t b u p
    have n : b ≠ x := by
      rintro rfl
      exact h z t (G.flip p)
    exact k z t b (mem_erase.mpr ⟨n,u⟩) p
  have g := l.2 A (v.trans (erase_subset _ _)) ⟨y,w⟩ r
  exact (mem_erase.mp (v (g i))).1 rfl

end Gibbs.Dilute

