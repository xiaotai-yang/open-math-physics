import Gibbs.Decode.Wall

/-! # A rectangular test in a fixed three-coordinate slice -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}

structure Frame (d : ℕ) where
  i : Fin d
  j : Fin d
  k : Fin d
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

def frame (h : 3 ≤ d) : Frame d :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩,⟨2,by omega⟩,by simp,by simp,by simp⟩

def axes (F : Frame d) : Finset (Fin d) := {F.i,F.j,F.k}
def side (n : ℕ) := 2000*n
def level (n : ℕ) : ℤ := 1000*n+1
def volume (d n : ℕ) : Region d := cube 0 (side n)
def bans (F : Frame d) (c : Bool) : ℕ → Bans d :=
  if c then plates F.k else plain
def W (F : Frame d) (c : Bool) (n : ℕ) := box (bans F c (side n)) 0 (side n)
def model (F : Frame d) (c : Bool) (n : ℕ) := code (W F c n) (axes F) (volume d n)
def plane (F : Frame d) (a t : ℤ) : Site d :=
  fun l => if l = F.i then a else if l = F.k then t else 0

@[simp] lemma first (F : Frame d) (a t : ℤ) : plane F a t F.i = a := by simp [plane]
@[simp] lemma second (F : Frame d) (a t : ℤ) : plane F a t F.j = 0 := by
  simp [plane,F.ij.symm,F.jk]
@[simp] lemma third (F : Frame d) (a t : ℤ) : plane F a t F.k = t := by simp [plane,F.ik.symm]

lemma hor (F : Frame d) (a t b : ℤ) :
    update (plane F a t) F.i b = plane F b t := by
  funext l
  by_cases e : l = F.i
  · subst l;simp
  · rw [update_of_ne e];simp [plane,e]

lemma vert (F : Frame d) (a t b : ℤ) :
    update (plane F a t) F.k b = plane F a b := by
  funext l
  by_cases e : l = F.k
  · subst l;simp
  · rw [update_of_ne e];simp [plane,e]

lemma axis_count (F : Frame d) : (axes F).card = 3 := by
  simp [axes,F.ij,F.ik,F.jk]

lemma level_odd (n : ℕ) : level n % 2 = 1 := by unfold level;omega
lemma level_between (l : 0 < n) : 0 < level n ∧ level n < side n := by unfold level side;omega
lemma side_even (n : ℕ) : (side n : ℤ) % 2 = 0 := by unfold side;omega


end Gibbs.Loop
