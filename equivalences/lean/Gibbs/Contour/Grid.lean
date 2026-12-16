import Gibbs.Blocks.Certificate

/-! # A grid based at the coordinate of the newly exposed side -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

def addr (u : ℕ) (z : ℤ) (p : Site 2) : Site 2 := fun i => slot u (p i-z)
def point (u : ℕ) (z : ℤ) (j : Site 2) : Site 2 := fun i => z + j i * (100*u:ℤ)

lemma index_close (h : 0 < u) (p : Site 2) : Near (100*u) (point u z (addr u z p)) p := by
  intro i
  have v := between h (p i-z)
  change (z+edge u (p i-z)) - ↑(100*u) ≤ p i ∧ p i ≤ z+edge u (p i-z)+↑(100*u)
  omega

lemma slot_upper (h : 0 < u) (d : x ≤ y + (α * (400*u:ℕ):ℕ)) :
    slot u x ≤ slot u y + 4*α := by
  have v := between h y
  have b : 0 < (100*u:ℤ) := by omega
  have t := v.2
  unfold edge at t
  have e : x < (slot u y + 4*α + 1) * (100*u:ℤ) := by
    push_cast at d
    linarith
  exact Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul b).mpr e)

lemma indices (h : 0 < u) (d : Near (α*(400*u)) p q) :
    Near (4*α) (addr u z p) (addr u z q) := by
  intro i
  have a := d i
  have l := slot_upper (α:=α) (x:=p i-z) (y:=q i-z) h (by omega)
  have b := slot_upper (α:=α) (x:=q i-z) (y:=p i-z) h (by omega)
  unfold addr
  omega

def centers (I : Region 2) (u : ℕ) (z : ℤ) := I.image (addr u z)

lemma center_count (h : 0 < u) (d : Small I (α*(400*u))) (e : I.Nonempty) :
    (centers I u z).card ≤ (2*(4*α)+1)^2 := by
  apply small_card _ (e.image (addr u z))
  intro x b y c
  obtain ⟨i,w,rfl⟩ := mem_image.mp b
  obtain ⟨j,t,rfl⟩ := mem_image.mp c
  exact indices h (d _ w _ t)

end Gibbs.Contour
