import Gibbs.Sweep.Layer

/-! # A family of layers surrounded by a fixed exterior buffer -/
noncomputable section
open Finset
namespace Gibbs.Sweep
open Response Transport Potential Separation
variable {r s n t h N R q w L a b : ℕ} {Λ I W S D U V Z Ω : Region 2}
  {x y z : Site 2} {p c ε δ η θ J B : ℝ} {H : Sample 2} {F : Family 2}
  {ρ ν : State (Bits Λ)}
def width (R : ℕ) := 2*R+1
def stop (R : ℕ) := 4+width R
def buffer (R : ℕ) := 4*stop R
def level (Λ I : Region 2) (R r n : ℕ) := hood Λ I (4*r+width R*n)

lemma width_pos (R : ℕ) : 0 < width R := Nat.succ_pos _

lemma stop_ge (R : ℕ) : 4 ≤ stop R := Nat.le_add_right _ _

lemma buffer_ge (R : ℕ) : 4 ≤ buffer R := by
  have := stop_ge R
  rw [buffer]
  omega

lemma level_mono (Λ I : Region 2) (R r : ℕ) : Monotone (level Λ I R r) :=
  fun _ _ p => hood_mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _)

lemma final_level (Λ I : Region 2) (R r : ℕ) :
    level Λ I R r r = hood Λ I (stop R*r) := by rw [level,stop,add_mul]

lemma half (Λ I : Region 2) (R r : ℕ) :
    level Λ I R r r ⊆ hood Λ I (buffer R*r/2) := by
  rw [final_level,buffer,mul_assoc]
  exact hood_mono (by omega)

lemma inner (Λ I : Region 2) (R r n : ℕ) :
    hood Λ I (4*r) ⊆ level Λ I R r n := hood_mono (by omega)

lemma margin (v : U ⊆ level Λ I R r r) (h : s ≤ r) :
    hood Λ U s ⊆ hood Λ I (buffer R*r) := by
  rw [final_level] at v
  apply Remote.grow_hood v
  have y := Nat.mul_le_mul_right r (stop_ge R)
  rw [buffer,mul_assoc]
  omega

end Gibbs.Sweep
