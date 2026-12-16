import Gibbs.Circuit.Straight

/-! # The turn from a vertical input onto its horizontal line -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {D : Finset Pt} {R : Dir → Prop}

def inlet (w : Style) (s : Source) : Edge :=
  ((fromSide s).1, pos w s, if (fromSide s).2 then upper s else lower s)

lemma inlet_data (w : Style) (p : Dir) (i : Index) :
    inlet w (.inl (p,i)) = rim N p (site w p i) := by
  simp [inlet,fromSide,upper,lower,Relay.guard,rim,site]

lemma inlet_guard (w : Style) (h : guard s) :
    inlet w s = tap (tip w s) (opposite (fromSide s)) := by
  rw [tip,tap,opposite]
  simp only [second,first,inlet,upper,lower,if_pos h,level,up]
  rcases Bool.eq_false_or_eq_true (fromSide s).2 with j|j <;> simp [j]

lemma turn (w : Style) (o : (fromSide s).1 = true) :
    Feed w s (tap (pos w s,pos w s) (fromSide s)) ∧
    Feed w s (tap (pos w s,pos w s) east) := by
  have := center w s
  have := low_bound s
  have := high_bound s
  have := plenty
  have n : tap (pos w s,pos w s) (fromSide s) =
      (true,pos w s,pos w s+up (fromSide s).2) := by rw [tap,o];rfl
  rw [n,line_v,right,line_h,lo,hi,bot,top,if_pos o,if_pos o]
  dsimp only
  rcases Bool.eq_false_or_eq_true (fromSide s).2 with j|j <;> simp [j,up,o] <;> omega

lemma Seen.turn (h : Seen w g R D f) (v : used g s) (i : s ∉ mark w D)
    (o : (fromSide s).1 = true) :
    f (true,pos w s,pos w s+up (fromSide s).2) = middle w f s := by
  have := center w s
  have := plenty
  obtain ⟨p,q⟩ := Circuit.turn w o
  have c : Box (25*B) (75*B) (pos w s,pos w s) := by unfold Box;dsimp;omega
  have r := feed_eq (h.ok _ (core c R) (fun j => i (marked j q))) v p q
  rw [ports,ports,right,tap,o] at r
  apply Eq.trans r
  exact h.horizontal v i (by dsimp [cross,atAxis];omega) (by simp [lo,o])
    (by simp [hi,o];omega) (Or.inr (by omega)) (Or.inr (by omega))


end Gibbs.Circuit
