import Gibbs.Contour.Projection

/-! # Uniform length bound for all tangential coordinates -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

def spans (p : Site 2) (α n : ℕ) :=
  (univ : Finset (Fin 2)).biUnion fun i =>
    Icc (p i - ↑((α+2)*n)) (p i + ↑((α+2)*n))

lemma spans_card (p : Site 2) (α : ℕ) (v : 0 < n) :
    (spans p α n).card ≤ limit α * n := by
  unfold spans
  refine (card_biUnion_le_card_mul _ _ ((2*(α+2)+1)*n) ?_).trans ?_
  · intro i _
    rw [Int.card_Icc,add_mul _ 1,one_mul,mul_assoc]
    omega
  rw [card_univ,Fintype.card_fin,←mul_assoc]
  exact Nat.mul_le_mul_right n (by unfold limit; omega)

lemma in_span (h : 0 < u) (f : p ∈ I) (d : Small I (α*(400*u)))
    (v : r ≤ 115*u) (g : R ≤ u) (e : X ∈ seam Λ L (outline Λ I u z r))
    (b : ∀ y ∈ X, Near R q y) (i : Fin 2) : q i ∈ spans p α (400*u) := by
  obtain ⟨x,j,t⟩ := not_disjoint_iff.mp (mem_seam.mp e).2.2.2
  obtain ⟨_,y,l,m⟩ := mem_hood.mp (surrounded (n:=400*u) h (by omega) t)
  have u₀ := ((d _ f _ l).trans (m.trans (b _ j).symm)) i
  refine mem_biUnion.mpr ⟨i,mem_univ i,mem_Icc.mpr ?_⟩
  rw [add_mul]
  omega

end Gibbs.Contour
