import Gibbs.Contour.Isolate

/-! # Boundary insensitivity in the plane passes to all open restrictions -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar
variable {B : Site 2} {Y : Sample 2}

theorem inheritance (h : Boundary F) (b : Bounds F R J) : Boundary (localize F) := by
  have h₁ := boundary_strips b h
  have b₁ := bounds_strips b
  have h₂ := boundary_strips b₁ h₁
  have b₂ := bounds_strips b₁
  have h₄ := boundary_strips (bounds_strips b₂) (boundary_strips b₂ h₂)
  apply Restriction.inherit_boundary h₄
  rintro T ⟨H,e,j,g⟩
  obtain ⟨x,l,t⟩ := T.cube
  exact ⟨four x l H,member_two b₂ (member_two b e x l 0) x l 1,j,isolate j g t⟩

end Gibbs.Contour
