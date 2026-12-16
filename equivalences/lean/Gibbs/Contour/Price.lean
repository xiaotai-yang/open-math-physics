import Gibbs.Contour.Fits

/-! # Uniform price of every shell in the ladder -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar

lemma price (h : RangeOn Λ L R) (m : Chart.Ready (limit α) R K c k)
    (b : IsCube Λ) (f : I ⊆ Λ) (e : I.Nonempty) (g : Small I (α*window k))
    (v : 0 < u) (l : 110*u ≤ t) (p : t+50*wide k ≤ 115*u)
    (d : slack k ≤ u) (j : window k = 400*u) (y : R ≤ wide k) :
    Affordable Λ (clean Λ (outline Λ I u z t) a z R (wide k))
      (seam Λ L (outline Λ I u z (t+50*wide k))) R K c
      (Chart.area (limit α) R * (k:ℝ)) := by
  rw [j] at g
  unfold slack at d
  obtain ⟨Q,o⟩ := path h I u z (t+50*wide k)
  obtain ⟨x,q⟩ := e
  refine m _ _ _ (fun X n => (mem_seam.mp n).1) Q _ (spans x α (400*u))
    (fits b f h v l p d o) (mark_count v g ⟨x,q⟩) ?_ ?_
  · rw [j]
    exact spans_card x α (by omega)
  exact fun X n => in_span v q g p (by omega) n (o X n).1 _

end Gibbs.Contour
