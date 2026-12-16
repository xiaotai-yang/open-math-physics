import Gibbs.Contour.Price

/-! # A shell contracts despite arbitrary bounded changes on the line -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar

def fee (J : ℝ) (α R : ℕ) : ℝ := 4*(J*Chart.area (limit α) R)

lemma one (rate : Rate H R K c) (hp : 0 < K) (pos : 0 ≤ J)
    (ht : HermitianOn H.sites L) (h : RangeOn H.sites L R) (ib : Incident H.sites L J)
    (o : Along H.sites L H.D a z R) (m : Chart.Ready (limit α) R K c k)
    (f : I ⊆ H.sites) (e : I.Nonempty) (g : Small I (α*window k))
    (v : 0 < u) (l : 110*u ≤ t) (p : t+50*wide k ≤ 115*u)
    (d : slack k ≤ u) (j : window k = 400*u) (y : R ≤ wide k)
    (i : outline H.sites I u z t ⊆ H.sites) :
    Contraction.Diameter (Exchange.replace H L ht) i
      (hood H.sites (outline H.sites I u z t) (slack k))
      (1-reserve (fee J α R * k)) := by
  obtain ⟨q,r,s⟩ := canonical o (outline H.sites I u z t) (wide k)
  have w := tubular (z:=z) (w:=wide k) H.cube f v l
  rw [show fee J α R * k = 4*(J*(Chart.area (limit α) R*(k:ℝ))) by unfold fee; ring]
  exact Exchange.diameter rate hp ht ib pos i (hood_mono (by omega)) hood_sub
    ((subset_of_eq w).trans (hood_mono (by unfold slack; omega))) q r s
    (price h m H.cube f e g v l p d j y)

end Gibbs.Contour
