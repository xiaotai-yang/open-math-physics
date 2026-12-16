import Gibbs.Density.View

/-! # Diagonal lines through a square in the maximum metric -/
noncomputable section
open Finset
namespace Gibbs.Density
variable {r s n t l h N R : ℕ} {Λ I W S D U : Region 2} {x y z a : Site 2}
def diag (z : Site 2) (p : Sign) (x : Site 2) :=
  (facing p x 0 - facing p z 0) - (facing p x 1 - facing p z 1)

lemma diag_mem (p : Sign) (u : x ∈ ball z n) :
    diag z p x ∈ Icc (-2*(n:ℤ)) (2*n) := by
  have a := viewed (mem_ball.mp u) p 0
  have b := viewed (mem_ball.mp u) p 1
  rw [mem_Icc,diag]
  omega

lemma aligned {p : Sign} (q : diag z p x = diag z p y) (i : Fin 2) :
    facing p y i - facing p x i = facing p y 0 - facing p x 0 := by
  rw [diag,diag] at q
  fin_cases i
  · rfl
  · change facing p y 1 - facing p x 1 = _
    omega

lemma Sees.le {p : Sign} (a : Sees (t+h) I x p) (u : Near t x y)
    (v : y ∈ Λ) (b : y ∉ hood Λ I t) (q : diag z p x = diag z p y)
    (m : facing p x 0 % h = facing p y 0 % h) :
    facing p y 0 ≤ facing p x 0 := by
  by_contra! k
  have d : (h:ℤ) ∣ (facing p y 0 - facing p x 0) := Int.ModEq.dvd m
  have e := Int.le_of_dvd (sub_pos.mpr k) d
  refine b (a.forward v u fun i => ?_)
  have l := aligned q i
  omega

end Gibbs.Density
