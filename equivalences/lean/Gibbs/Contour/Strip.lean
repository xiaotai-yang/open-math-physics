import Gibbs.Contour.Steps

/-! # Planar boundary insensitivity is stable along a single coordinate strip -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar

open Filter
def Strips (F : Family 2) (R : ℕ) (J : ℝ) : Family 2 :=
  {T | ∃ H ∈ F, ∃ a z L, ∃ t : HermitianOn H.sites L, RangeOn H.sites L R ∧
    Incident H.sites L J ∧ Along H.sites L H.D a z R ∧ T = Exchange.replace H L t}

theorem bounds_strips (b : Bounds F R J) : Bounds (Strips F R J) R J := by
  refine ⟨b.nonneg,?_,?_⟩
  · rintro _ ⟨_,_,_,_,_,_,h,_,_,rfl⟩
    exact h
  rintro _ ⟨_,_,_,_,_,_,_,h,_,rfl⟩
  exact h

/-- The interaction in the strip may change by an amount of order one,
and may fail to commute with any of the original terms. -/
theorem boundary_strips (b : Bounds F R J) (h : Boundary F) : Boundary (Strips F R J) := by
  obtain ⟨K,c,p,q,k⟩ := rates b h
  let α := Scale.need 2
  apply from_shells (bounds_strips b) (C:=fee J α R)
  · have := b.nonneg
    unfold fee
    positivity
  filter_upwards [Chart.ready (a:=limit α) (by unfold limit; omega) R p q,
    eventually_ge_atTop 1,eventually_ge_atTop R] with n m v u
  rintro _ ⟨H,x,a,z,L,t,g,o,e,rfl⟩ I i j y
  exact ladder (k H x) p b.nonneg t g o e m i j y v u

end Gibbs.Contour
