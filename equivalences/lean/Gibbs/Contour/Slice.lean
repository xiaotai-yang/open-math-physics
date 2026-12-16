import Gibbs.Contour.Strip

/-! # Deleting all terms that cross a coordinate threshold -/
noncomputable section
open Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar
variable {B : Site 2} {Y : Sample 2}

def Stays (a : Fin 2) (z : ℤ) (X : Region 2) :=
  ∀ p ∈ X, ∀ q ∈ X, p a ≤ z → q a ≤ z

def slice (a : Fin 2) (z : ℤ) (D : Interaction 2) : Interaction 2 := by
  classical
  exact fun X => if Stays a z X then D X else 0

lemma slice_cases (a : Fin 2) (z : ℤ) (D : Interaction 2) (X : Region 2) :
    slice a z D X = 0 ∨ (Stays a z X ∧ slice a z D X = D X) := by
  unfold slice
  split <;> simp_all

lemma same (h : Stays a z X) : slice a z D X = D X := by
  unfold slice
  exact if_pos h

lemma slice_range (h : RangeOn Λ D R) : RangeOn Λ (slice a z D) R := by
  intro X b f
  have v := ((slice_cases a z D X).resolve_left f).2
  exact h X b (v ▸ f)

lemma slice_herm (h : HermitianOn Λ D) : HermitianOn Λ (slice a z D) := by
  intro X b
  rcases slice_cases a z D X with v|⟨_,v⟩
  · rw [v]; exact Matrix.isHermitian_zero
  rw [v]; exact h _ b

lemma slice_incident (h : Incident Λ D J) : Incident Λ (slice a z D) J := by
  intro x t
  refine le_trans (sum_le_sum fun X _ => ?_) (h x t)
  split
  · unfold slice
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  exact le_rfl

end Gibbs.Contour
