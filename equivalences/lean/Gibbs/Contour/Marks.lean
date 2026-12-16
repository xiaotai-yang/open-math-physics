import Gibbs.Contour.Lines

/-! # Bounded sets of marks shared by both coordinate axes -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

def faces (u : ℕ) (z : ℤ) (r : ℕ) (j : Site 2) :=
  (univ : Finset (Fin 2)).biUnion fun a =>
    ({point u z j a - r, point u z j a + r} : Finset ℤ)

def marks (I : Region 2) (u : ℕ) (z : ℤ) (r : ℕ) :=
  insert z ((centers I u z).biUnion (faces u z r))

def limit (α : ℕ) := 1 + 4*(2*(4*α)+1)^2 + 2*(2*(α+2)+1)

lemma mark_count (h : 0 < u) (d : Small I (α*(400*u))) (e : I.Nonempty) :
    (marks I u z r).card ≤ limit α := by
  refine (card_insert_le _ _).trans ?_
  have v := center_count (z:=z) h d e
  have l := card_biUnion_le_card_mul (centers I u z) (faces u z r) 4 (by
    intro j _
    unfold faces
    have b := card_biUnion_le_card_mul (univ : Finset (Fin 2))
      (fun a => ({point u z j a - r, point u z j a + r} : Finset ℤ)) 2
      (fun _ _ => (card_insert_le _ _).trans (by simp))
    simpa using b)
  unfold limit
  omega

lemma mark (b : p ∈ I)
    (e : x = point u z (addr u z p) a - r ∨ x = point u z (addr u z p) a + r) :
    x ∈ marks I u z r ∧ Line z u r x := by
  constructor
  · apply mem_insert_of_mem
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem (addr u z) b,
      mem_biUnion.mpr ⟨a,mem_univ a,by simpa only [mem_insert,mem_singleton] using e⟩⟩
  rcases e with rfl|rfl
  · exact line_left _ _ _ _
  exact line_right _ _ _ _

end Gibbs.Contour
