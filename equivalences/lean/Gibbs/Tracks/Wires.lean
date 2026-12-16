import Gibbs.Tracks.Styling

/-! # Straight input rays, right-angle turns and disjoint test loops -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def lower (s : Source) := if guard s then 10*B+1 else 0
def upper (s : Source) := if guard s then 90*B else N
def lo (w : Style) (s : Source) :=
  if (fromSide s).1 then pos w s+1 else if (fromSide s).2 then 25*B+1 else lower s
def hi (s : Source) :=
  if (fromSide s).1 then 75*B else if (fromSide s).2 then upper s else 75*B
def bot (w : Style) (s : Source) :=
  if (fromSide s).2 then pos w s+1 else lower s
def top (w : Style) (s : Source) :=
  if (fromSide s).2 then upper s else pos w s

def Feed (w : Style) (s : Source) (e : Edge) :=
  e.2.1 = pos w s ∧
    if e.1 then (fromSide s).1 = true ∧ bot w s ≤ e.2.2 ∧ e.2.2 ≤ top w s
    else lo w s ≤ e.2.2 ∧ e.2.2 ≤ hi s

def Rail (t : Test) (e : Edge) :=
  if e.1 then (e.2.1 = col t ∨ e.2.1 = col t + 4) ∧ 25*B < e.2.2 ∧ e.2.2 ≤ 75*B
  else (e.2.1 = 25*B ∨ e.2.1 = 75*B) ∧ col t < e.2.2 ∧ e.2.2 ≤ col t + 4

lemma Feed.unique (l : Feed w s e) (h : Feed w u e) : s = u :=
  same_pos (l.1.symm.trans h.1)

lemma Rail.unique (l : Rail t e) (h : Rail j e) : t = j := by
  rcases e with ⟨a,x,y⟩
  cases a <;> simp [Rail] at l h <;> apply different <;> omega

lemma Feed.no_rail (l : Feed w s e) (t : Test) : ¬Rail t e := by
  intro i
  have := l.1
  have := center w s
  have := columns t
  have := plenty
  unfold Rail at i
  split at i <;> omega

lemma line_h : Feed w s (false,y,x) ↔ y = pos w s ∧ lo w s ≤ x ∧ x ≤ hi s := by
  simp [Feed]

lemma line_v : Feed w s (true,x,y) ↔
    x = pos w s ∧ (fromSide s).1 = true ∧ bot w s ≤ y ∧ y ≤ top w s := by simp [Feed]

lemma loop_h : Rail t (false,y,x) ↔
    (y = 25*B ∨ y = 75*B) ∧ col t < x ∧ x ≤ col t+4 := by simp [Rail]
lemma loop_v : Rail t (true,x,y) ↔
    (x = col t ∨ x = col t+4) ∧ 25*B < y ∧ y ≤ 75*B := by simp [Rail]


end Gibbs.Tracks
