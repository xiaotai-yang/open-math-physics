import Gibbs.Contour.Check

/-! # The two-scale chart on the actual swap seam -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

variable {t : ℕ} {Q : Chart}

lemma tubular (c : IsCube Λ) (f : I ⊆ Λ) (v : 0 < u) (l : 110*u ≤ t) :
    outline Λ I u z (t+50*w) = hood Λ (outline Λ I u z t) (50*w) :=
  Subset.antisymm (clip c f v (by omega) le_rfl) (double_hood le_rfl)

lemma fits (c : IsCube Λ) (f : I ⊆ Λ) (h : RangeOn Λ L R)
    (v : 0 < u) (l : 110*u ≤ t) (b : t+50*w ≤ 115*u) (d : 100*w ≤ u)
    (m : Path I (seam Λ L (outline Λ I u z (t+50*w))) u z (t+50*w) R Q) :
    Q.Fits Λ (clean Λ (outline Λ I u z t) a z R w)
      (seam Λ L (outline Λ I u z (t+50*w))) (marks I u z (t+50*w)) R w := by
  refine ⟨fun X e => (m X e).1,fun X e => (m X e).2.1,?_,?_⟩
  · intro X e Y g _ y
    exact (m X e).2.2.apart (m Y g).2.2 v (by omega) b (y.mono (by omega))
  intro X e s y j g p r
  have z₀ := tubular (z:=z) (w:=w) c f v l
  exact mem_clean.mpr ⟨buffer h e (subset_of_eq z₀.symm) (subset_of_eq z₀) y j r,
    off_strip v (by omega) b y j d (m X e) g r⟩

end Gibbs.Contour
