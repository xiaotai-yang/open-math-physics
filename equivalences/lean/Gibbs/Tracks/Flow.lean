import Gibbs.Tracks.Sides

/-! # The vertical update at a crossing -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def Connected (w : Style) (g : Gate) (e : Edge) :=
  (∃ s, used g s ∧ Feed w s e) ∨ ∃ t, Rail t e

def changeAt (w : Style) (g : Gate) (t : Test) (c : Pt) (x : 𝔹) :=
  ∑ s, if c = (col t, pos w s) then increment g t s x else 0

lemma change_add (w : Style) (g : Gate) (t : Test) (c : Pt) (x y : 𝔹) :
    changeAt w g t c (x+y) = changeAt w g t c x + changeAt w g t c y := by
  unfold changeAt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split
  · exact increment_add _ _ _ _ _
  · rw [add_zero]

lemma change_known (w : Style) (g : Gate) (t : Test) (c : Pt) (m n : Ports)
    (h : ∀ p, Connected w g (tap c p) → m p = n p) :
    changeAt w g t c (m west) = changeAt w g t c (n west) := by
  refine sum_congr rfl fun s _ => ?_
  split
  · rename_i l
    by_cases b : used g s
    · rw [h west (Or.inl ⟨s,b,by rw [l]; exact passed _ _ _⟩)]
    · rw [increment_off b,increment_off b]
  · rfl

lemma change_away (h : c.1 ≠ col t) (w : Style) (g : Gate) (x : 𝔹) :
    changeAt w g t c x = 0 :=
  sum_eq_zero fun _ _ => if_neg (fun e => h (congrArg Prod.fst e))

lemma change_empty (h : c.2 < 40*B ∨ 42*B < c.2) (w : Style) (g : Gate) (t : Test) (x : 𝔹) :
    changeAt w g t c x = 0 := by
  refine sum_eq_zero fun s _ => if_neg ?_
  intro j
  have u : c.2 = pos w s := congrArg Prod.snd j
  have := center w s
  omega

lemma change_sum (w : Style) (g : Gate) (t : Test) (y : ℤ) (x : 𝔹) :
    changeAt w g t (col t,y) x = ∑ s, if y = pos w s then increment g t s x else 0 :=
  sum_congr rfl fun _ _ => by simp


end Gibbs.Tracks
