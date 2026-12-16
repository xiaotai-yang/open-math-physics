import Gibbs.Geometry.Cubes

/-! # Adjacent intervals on an integer line -/
noncomputable section
open Finset
namespace Gibbs.Blocks

variable {s r k : ℕ} {x y z : ℤ} {m : Finset ℤ}

def close (r : ℕ) (x y : ℤ) := x-r ≤ y ∧ y ≤ x+r

lemma close.symm (h : close r x y) : close r y x := by
  unfold close at *
  omega

lemma close.mono (h : close r x y) (a : r ≤ s) : close s x y := by
  unfold close at *
  omega

lemma close.trans (h : close r x y) (t : close s y z) : close (r+s) x z := by
  unfold close at *
  omega

def slot (s : ℕ) (x : ℤ) := x / (100*s:ℤ)
def edge (s : ℕ) (x : ℤ) := slot s x * (100*s:ℤ)

lemma between (h : 0 < s) (x : ℤ) :
    edge s x ≤ x ∧ x < edge s x + 100*s := by
  unfold edge slot
  refine ⟨Int.ediv_mul_le _ (by omega),?_⟩
  have g := Int.lt_ediv_add_one_mul_self x (by omega : 0 < (100*s:ℤ))
  rwa [add_mul,one_mul] at g

lemma same_slot (h : 0 < s) (a : slot s x = slot s y) : close (100*s) x y := by
  have m := between h x
  have n := between h y
  have e : edge s x = edge s y := by rw [edge,a,edge]
  unfold close
  omega

lemma nearby (h : 0 < s) (a : close (17*s) x y) : close 1 (slot s x) (slot s y) := by
  have m := between h x
  have n := between h y
  have p : 0 < (100*s:ℤ) := by omega
  unfold edge at m n
  unfold close at a ⊢
  have imp (i j : ℤ) (u : i * (100*s:ℤ) < j * (100*s:ℤ) + 200*s) : i ≤ j + 1 := by
    by_contra! e
    have v := mul_le_mul_of_nonneg_right (by omega : j + 2 ≤ i) p.le
    rw [add_mul,two_mul] at v
    omega
  have g := imp (slot s x) (slot s y) (by omega)
  have b := imp (slot s y) (slot s x) (by omega)
  omega

lemma near_edge (h : 0 < s) (a : close (17*s) x y) :
    close (100*s) (edge s x) (edge s y) := by
  obtain ⟨u,v⟩ := nearby h a
  have p : 0 ≤ (100*s:ℤ) := by omega
  have g := mul_le_mul_of_nonneg_right u p
  have b := mul_le_mul_of_nonneg_right v p
  rw [add_mul,Nat.cast_one,one_mul] at b
  rw [sub_mul,Nat.cast_one,one_mul] at g
  unfold close edge
  omega

end Gibbs.Blocks
