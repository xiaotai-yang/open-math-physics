import Gibbs.Pruning.Pane

/-! # Every intact child is retained inside an active parent -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
namespace Gibbs.Pruning
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}

lemma Active.not_past (h : Active n w P.retains) (p : Dir) : ¬P.past (length n) p :=
  fun j => h ⟨p,Pane.absent_tip w j⟩

lemma Active.visible (h : Active n w P.retains)
    (l : 0 ≤ t) (j : t < length n) (v : 0 ≤ x) (r : x < N)
    (low : P.full (length (n+1)) (a,false) ∨ 10*B < x)
    (high : P.full (length (n+1)) (a,true) ∨ x < 90*B) :
    P.within a (length n * x + t) := by
  have u := h.not_past (a,false)
  have k := h.not_past (a,true)
  simp only [Pane.full,Pane.past,Bool.false_eq_true,↓reduceIte,next,not_le] at low high u k
  have m := (Pane.bounds l j x).2
  apply Pane.span _ _ _ _ _ m l
  · rcases low with b|b
    · exact b.trans (mul_nonneg (len_pos n).le v)
    · exact u.le.trans (mul_le_mul_of_nonneg_left (by omega) (len_pos n).le)
  rcases high with b|b
  · exact (mul_le_mul_of_nonneg_left (by omega) (len_pos n).le).trans b
  · exact (mul_le_mul_of_nonneg_left (by omega) (len_pos n).le).trans k.le

lemma Active.occupies (h : Active n w P.retains) (i : Intact (P.full (length (n+1))) c) :
    Occupies n (viewAt (length n) c P.retains) := by
  intro z j a
  rw [view_axis]
  exact h.visible (j.axis a).1 (j.axis a).2 (i.1.axis a).1 (i.1.axis a).2
    (i.2 (a,false)) (i.2 (a,true))

lemma Active.crosses (h : Active n w P.retains) (s : Source) (a : Bool)
    (l : 0 ≤ t) (j : t < length n) : P.within a (length n * pos w s + t) := by
  have := center w s
  have := plenty
  exact h.visible l j (by omega) (by unfold N;omega) (.inr (by omega)) (.inr (by omega))

lemma Active.tip_check (h : Active n w P.retains) (i : Rect 0 (length n) z)
    (s : Source) :
    P.retains (tile (length n) (tip w s) z) ↔
      P.within (fromSide s).1
        (length n * level (fromSide s).2 + atAxis z (fromSide s).1) := by
  constructor
  · intro k
    simpa only [view_axis,tip,first] using k (fromSide s).1
  intro k a
  rw [view_axis,tip]
  rcases Bool.eq_or_eq_not a (fromSide s).1 with rfl|rfl
  · rwa [first]
  · rw [show atAxis (point (fromSide s).1 (level (fromSide s).2) (pos w s)) (!(fromSide s).1)
        = pos w s from second ..]
    exact h.crosses s _ (i.axis _).1 (i.axis _).2

end Gibbs.Pruning
