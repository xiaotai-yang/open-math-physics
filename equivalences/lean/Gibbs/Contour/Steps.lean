import Gibbs.Contour.One
import Gibbs.Planar.Criterion

/-! # Placement of all shells, including the terminal shell -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}
variable {t : ℕ} {H : Sample 2} {F : Family 2} {J K c : ℝ}
open Planar

def unitSize (k : ℕ) := slack k * turns k
def radius (k h : ℕ) := 110*unitSize k + (4*slack k)*h

lemma size_le (k : ℕ) : slack k ≤ unitSize k :=
  Nat.le_mul_of_pos_right _ (turns_pos _)

lemma window_eq (k : ℕ) : window k = 400*unitSize k := by
  unfold window spacing unitSize
  omega

lemma rad_lower (k n : ℕ) : 110*unitSize k ≤ radius k n :=
  Nat.le_add_right _ _

lemma rad_upper (l : n ≤ turns k) : radius k n + 50*wide k ≤ 115*unitSize k := by
  have a := Nat.mul_le_mul_left (4*slack k) l
  rw [mul_assoc 4 (slack k) (turns k)] at a
  change _ ≤ 4*unitSize k at a
  have e := size_le k
  change 100*wide k ≤ unitSize k at e
  unfold radius
  omega

lemma ladder (rate : Rate H R K c) (hp : 0 < K) (pos : 0 ≤ J)
    (ht : HermitianOn H.sites L) (h : RangeOn H.sites L R) (ib : Incident H.sites L J)
    (o : Along H.sites L H.D a z R) (m : Chart.Ready (limit α) R K c k)
    (f : I ⊆ H.sites) (e : I.Nonempty) (g : Small I (α*window k))
    (v : 0 < k) (y : R ≤ k) :
    ∃ A, Ladder (Exchange.replace H L ht) I (hood H.sites I (window k))
      (slack k) (turns k) (reserve (fee J α R * k)) A := by
  have p : 0 < unitSize k := v.trans_le ((le_slack k).trans (size_le k))
  refine ⟨fun n => outline H.sites I (unitSize k) z (radius k n),
    inside f p (by have := rad_lower k 0; omega),?_,?_,?_⟩
  · intro n b
    exact surrounded p (by have := rad_upper b; rw [window_eq]; omega)
  · intro n _
    apply double_hood
    simp only [radius,Nat.mul_succ,add_assoc,le_refl]
  exact fun n j => one rate hp pos ht h ib o m f e g p (rad_lower k n)
    (rad_upper j.le) (size_le k) (window_eq k) (y.trans (le_wide _))

end Gibbs.Contour
