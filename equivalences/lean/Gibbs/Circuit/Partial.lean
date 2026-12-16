import Gibbs.Tracks.Local

/-! # Prefix sums of the vertical check -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}

def tally (w : Style) (g : Gate) (a : Assignment) (t : Test) (y : ℤ) :=
  ∑ s, if pos w s < y then increment g t s (a s) else 0

lemma entry (w : Style) (g : Gate) (a : Assignment) (t : Test)
    (h : y ≤ 40*B) : tally w g a t y = 0 := by
  refine sum_eq_zero fun s _ => if_neg ?_
  have := center w s
  omega

lemma exit_tally (w : Style) (g : Gate) (a : Assignment) (t : Test) (h : 42*B < y) :
    tally w g a t y = check g a t := by
  rw [← by_sources]
  apply sum_congr rfl
  intro s _
  rw [if_pos (show pos w s < y from lt_of_le_of_lt (center _ _).2 h)]

def addAt (w : Style) (g : Gate) (a : Assignment) (t : Test) (y : ℤ) :=
  ∑ s, if y = pos w s then increment g t s (a s) else 0

lemma tally_step (w : Style) (g : Gate) (a : Assignment) (t : Test) (y : ℤ) :
    tally w g a t y + tally w g a t (y+1) = addAt w g a t y := by
  unfold tally addAt
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases i : pos w s < y
  · rw [if_pos i,if_pos (by omega),if_neg (by omega),double]
  by_cases l : y = pos w s
  · rw [if_neg i,if_pos (by omega),if_pos l,zero_add]
  · rw [if_neg i,if_neg (by omega),if_neg l,add_zero]

def across (f : Canvas) (t : Test) (w : Style) : Assignment :=
  fun s => ports f (col t,pos w s) west

lemma change_across (f : Canvas) (t : Test) (w : Style) (g : Gate) (y : ℤ) :
    changeAt w g t (col t,y) (ports f (col t,y) west) = addAt w g (across f t w) t y := by
  rw [change_sum,addAt]
  refine sum_congr rfl fun s _ => ?_
  split
  · rename_i h;rw [h];rfl
  · rfl

lemma adjusted (i : ∀ s, used g s → across f t w s = a s) (y : ℤ) :
    changeAt w g t (col t,y) (ports f (col t,y) west) = addAt w g a t y := by
  rw [change_across,addAt,addAt]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : used g s
  · rw [i s h]
  · rw [increment_off h,increment_off h]


end Gibbs.Circuit
