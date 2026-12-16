import Gibbs.Circuit.Visible

/-! # Propagation on a retained segment without faults -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {D : Finset Pt} {R : Dir → Prop}

lemma Seen.track (h : Seen w g R D f) (v : used g s) (i : s ∉ mark w D)
    (t : Bool) (e : l ≤ r) (a : 0 ≤ l) (b : r ≤ N)
    (m : R (t,false) ∨ 10*B < l) (n : R (t,true) ∨ r ≤ 90*B)
    (j : ∀ y, l ≤ y → y ≤ r → Feed w s (t,pos w s,y)) :
    f (t,pos w s,l) = f (t,pos w s,r) := by
  refine along (fun y => f (t,pos w s,y)) e ?_
  intro y u p
  have l' : Feed w s (tap (point t y (pos w s)) (t,false)) := by
    rw [directed,show up false = 0 from rfl,add_zero]
    exact j _ u p.le
  have r' : Feed w s (tap (point t y (pos w s)) (t,true)) := by
    rw [directed,show up true = 1 from rfl]
    exact j _ (by omega) p
  have q := feed_eq (h.ok _ (strip (center w s) u p t a b m n) (fun o =>
    i (marked o l'))) v l' r'
  simp only [ports,directed,show up false = 0 from rfl,show up true = 1 from rfl,add_zero] at q
  exact q

lemma Seen.horizontal (h : Seen w g R D f) (v : used g s) (i : s ∉ mark w D)
    (e : l ≤ r) (a : lo w s ≤ l) (b : r ≤ hi s)
    (m : R west ∨ 10*B < l) (n : R east ∨ r ≤ 90*B) :
    f (false,pos w s,l) = f (false,pos w s,r) :=
  h.track v i false e ((span w s).1.trans a) (b.trans (span w s).2.2.2) m n
    (fun _ x y => line_h.mpr ⟨rfl,a.trans x,y.trans b⟩)

lemma Seen.crossing (h : Seen w g R D f) (v : used g s) (i : s ∉ mark w D) (t : Test) :
    across f t w s = middle w f s := by
  have := span w s
  have := columns t
  have := plenty
  simp only [across,ports,left,middle]
  exact (h.horizontal v i (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega))).symm


end Gibbs.Circuit
