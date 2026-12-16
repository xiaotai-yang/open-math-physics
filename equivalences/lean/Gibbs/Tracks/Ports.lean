import Gibbs.Tracks.Wires

/-! # The exact ports used by a crossing -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

@[simp] lemma left (c : Pt) : tap c west = (false,c.2,c.1) := by simp [tap,cross,atAxis,up]
@[simp] lemma right (c : Pt) : tap c east = (false,c.2,c.1+1) := by simp [tap,cross,atAxis,up]
@[simp] lemma down (c : Pt) : tap c south = (true,c.1,c.2) := by simp [tap,cross,atAxis,up]
@[simp] lemma high (c : Pt) : tap c north = (true,c.1,c.2+1) := by simp [tap,cross,atAxis,up]

lemma side_cases (p : Dir) : p = west ∨ p = east ∨ p = south ∨ p = north := by
  rcases p with ⟨_|_,_|_⟩ <;> simp [west,east,south,north]

lemma low_bound (s : Source) : 0 ≤ lower s ∧ lower s ≤ 10*B+1 := by
  have := plenty
  unfold lower
  split <;> omega

lemma high_bound (s : Source) : 90*B ≤ upper s ∧ upper s ≤ N := by
  have := plenty
  unfold upper N
  split <;> omega

lemma span (w : Style) (s : Source) :
    0 ≤ lo w s ∧ lo w s ≤ 50*B ∧ 75*B ≤ hi s ∧ hi s ≤ N := by
  have := plenty
  have := center w s
  have := low_bound s
  have := high_bound s
  unfold lo hi
  split_ifs <;> unfold N at * <;> omega

lemma passed (w : Style) (s : Source) (t : Test) :
    Feed w s (tap (col t,pos w s) west) := by
  rw [left,line_h]
  have := columns t
  have := plenty
  have := span w s
  dsimp only
  omega

lemma Rail.window (h : Rail t (tap c p)) :
    col t ≤ c.1 ∧ c.1 ≤ col t+4 ∧ 25*B ≤ c.2 ∧ c.2 ≤ 75*B := by
  have := plenty
  rcases side_cases p with rfl|rfl|rfl|rfl <;>
    simp only [left,right,down,high,loop_h,loop_v] at h <;> omega

lemma Feed.stripe (h : Feed w s (tap c p)) : c.1 = pos w s ∨ c.2 = pos w s := by
  rcases side_cases p with rfl|rfl|rfl|rfl <;>
    simp only [left,right,down,high,line_h,line_v] at h <;> tauto


end Gibbs.Tracks
