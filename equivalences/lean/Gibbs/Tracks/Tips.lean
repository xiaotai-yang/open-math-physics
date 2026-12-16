import Gibbs.Tracks.Outer

/-! # A guard tip has exactly one inward port -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def level (a : Bool) := if a then 90*B else 10*B
def tip (w : Style) (s : Source) :=
  point (fromSide s).1 (level (fromSide s).2) (pos w s)
def Pin (w : Style) (c : Pt) (s : Source) := guard s ∧ c = tip w s

lemma tip_out (w : Style) (s : Source) : Outside (tip w s) (fromSide s) := by
  have := plenty
  rw [Outside,tip,first]
  unfold level
  split <;> omega

lemma tip_inside (w : Style) (s : Source) : Rect 0 N (tip w s) := by
  have := plenty
  have := center w s
  rw [tip,onAxis]
  unfold level N
  split <;> omega

lemma tip_ray (h : guard s) :
    Feed w s (tap (tip w s) (opposite (fromSide s))) := by
  have := center w s
  have := plenty
  rw [(tip_out _ _).ray,onRay,tip,second,first,lower,upper,if_pos h,if_pos h]
  simp only [opposite,level,up]
  rcases Bool.eq_false_or_eq_true (fromSide s).2 with u|u <;> simp [u] <;> omega

lemma tip_only (a : guard s) (h : Feed w u (tap (tip w s) p)) :
    s = u ∧ p = opposite (fromSide s) := by
  obtain ⟨v,_,r,l,j⟩ := (tip_out _ _).ray.mp h
  rw [tip,second] at r
  obtain rfl := same_pos r
  rw [tip,first,lower,if_pos a] at l
  rw [tip,first,upper,if_pos a] at j
  refine ⟨rfl,Prod.ext v ?_⟩
  change p.2 = !(fromSide s).2
  cases e : p.2 <;> cases f : (fromSide s).2 <;> simp [e,f,level,up] at l j ⊢

lemma Pin.unique (h : Pin w c s) (a : Pin w c u) : s = u := by
  have j := tip_ray (w := w) a.1
  rw [← a.2,h.2] at j
  exact (tip_only h.1 j).1

lemma pin_used (g : Gate) (j : guard s) : used g s := by
  rcases s with x|x; exact j.elim; exact trivial


end Gibbs.Tracks
