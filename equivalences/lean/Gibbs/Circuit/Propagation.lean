import Gibbs.Circuit.Elbow

/-! # A visible input has the same value at every test -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {D : Finset Pt} {R : Dir → Prop}

lemma accessible {a b : Bool} (v : (fromSide s).1 = a) (o : (fromSide s).2 = b)
    (m : guard s ∨ R (fromSide s)) :
    (R (a,b) ∨ 10*B < lower s) ∧ (R (a,b) ∨ upper s ≤ 90*B) := by
  rcases m with h|h
  · simp [upper,lower,h]
  · rw [← v,← o]
    simp [h]

lemma Seen.start (h : Seen w g R D f) (v : used g s) (i : s ∉ mark w D)
    (m : guard s ∨ R (fromSide s)) :
    f (inlet w s) = middle w f s := by
  have c := center w s
  have l := low_bound s
  have r := high_bound s
  have p := plenty
  have z : N = 100*B := rfl
  rcases (Bool.eq_false_or_eq_true (fromSide s).1).symm with a|a
  · unfold inlet middle
    rw [a]
    rcases (Bool.eq_false_or_eq_true (fromSide s).2).symm with b|b
    · rw [if_neg (by simp [b])]
      exact h.horizontal v i (by omega) (by simp [lo,a,b]) (by simp [hi,a,b];omega)
        (accessible a b m).1 (Or.inr (by omega))
    · rw [if_pos b]
      exact (h.horizontal v i (by omega) (by simp [lo,a,b];omega) (by simp [hi,a,b])
        (Or.inr (by omega)) (accessible a b m).2).symm
  · apply Eq.trans _ (h.turn v i a)
    rw [inlet,a]
    rcases (Bool.eq_false_or_eq_true (fromSide s).2).symm with b|b
    · rw [if_neg (by simp [b]),b,show up false = 0 from rfl,add_zero]
      apply h.track v i true (by omega) l.1 (by omega) (accessible a b m).1 (Or.inr (by omega))
      intro y u e
      exact line_v.mpr ⟨rfl,a,by simpa [bot,b] using u,by simpa [top,b] using e⟩
    · rw [if_pos b,b,show up true = 1 from rfl]
      symm
      apply h.track v i true (by omega) (by omega) r.2 (Or.inr (by omega)) (accessible a b m).2
      intro y u e
      exact line_v.mpr ⟨rfl,a,by simpa [bot,b] using u,by simpa [top,b] using e⟩


end Gibbs.Circuit
