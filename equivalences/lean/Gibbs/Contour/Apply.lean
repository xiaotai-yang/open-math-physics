import Gibbs.Contour.Slice

/-! # Each cut is an allowed strip change -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar
variable {B : Site 2} {Y : Sample 2}

lemma along (h : RangeOn Λ D R) : Along Λ (slice a z D) D a z R := by
  intro X b f x t
  have l : ¬Stays a z X := fun k => f (same k)
  have g : D X ≠ 0 := by
    intro n
    apply f
    simp [slice,n]
  unfold Stays at l
  push Not at l
  obtain ⟨p,e,q,i,y,v⟩ := l
  have := h X b g x t p e a
  have := h X b g x t q i a
  unfold close
  omega

def cutAt (a : Fin 2) (z : ℤ) (H : Sample 2) : Sample 2 :=
  Exchange.replace H (slice a z H.D) (slice_herm H.herm)

lemma member (b : Bounds F R J) (h : H ∈ F) (a : Fin 2) (z : ℤ) :
    cutAt a z H ∈ Strips F R J :=
  ⟨H,h,a,z,_,slice_herm H.herm,slice_range (b.range _ h),slice_incident (b.incident _ h),
    along (b.range _ h),rfl⟩

def two (B : Site 2) (w : ℕ) (a : Fin 2) (H : Sample 2) :=
  cutAt a (B a + w) (cutAt a (B a - 1) H)

lemma member_two (b : Bounds F R J) (h : H ∈ F) (B : Site 2) (w : ℕ) (a : Fin 2) :
    two B w a H ∈ Strips (Strips F R J) R J :=
  member (bounds_strips b) (member b h _ _) _ _

def four (B : Site 2) (w : ℕ) (H : Sample 2) :=
  two B w 1 (two B w 0 H)

end Gibbs.Contour
