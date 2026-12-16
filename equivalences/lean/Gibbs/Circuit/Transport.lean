import Gibbs.Circuit.Partial

/-! # One free starting value for each closed loop -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

def flow (w : Style) (g : Gate) (a : Assignment) (o : Test → 𝔹) (t : Test) (e : Edge) :=
  o t + if e.1 = true ∧ e.2.1 = col t then tally w g a t e.2.2 else 0

def Main (t : Test) (c : Pt) := c.1 = col t ∧ 25*B < c.2 ∧ c.2 < 75*B

lemma plain (v : check g a t = 0) (h : ¬Main t c) (p : Dir) :
    flow w g a o t (tap c p) = o t := by
  rw [flow,tap]
  apply add_eq_left.mpr
  dsimp only
  split
  · rename_i z
    have u : c.1 = col t := by simpa [z.1,cross,atAxis] using z.2
    have y : atAxis c p.1 = c.2 := by rw [z.1];rfl
    have := highlow p.2
    have := plenty
    unfold Main at h
    by_cases l : c.2 ≤ 25*B
    · exact entry _ _ _ _ (by omega)
    exact (exit_tally w g a t (by omega)).trans v
  · rfl

lemma idle (h : ¬Main t c) (x : 𝔹) : changeAt w g t c x = 0 := by
  by_cases l : c.1 = col t
  · have := plenty
    apply change_empty
    unfold Main at h
    omega
  exact change_away l _ _ _

lemma vertical (h : Main t c) (v : Rail t (tap c p)) : p = south ∨ p = north := by
  rcases side_cases p with rfl|rfl|rfl|rfl
  · rw [left,loop_h] at v
    unfold Main at h
    omega
  · rw [right,loop_h] at v
    unfold Main at h
    omega
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma main_step (o : Test → 𝔹) (t : Test) (w : Style) (g : Gate) (a : Assignment) (y : ℤ) :
    flow w g a o t (tap (col t,y) south) + flow w g a o t (tap (col t,y) north) =
      addAt w g a t y := by
  rw [down,high,flow,flow]
  simp only [if_true,eq_self,and_self]
  rw [add_add_add_comm,double,zero_add,tally_step]


end Gibbs.Circuit
