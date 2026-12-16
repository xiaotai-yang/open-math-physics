import Gibbs.Tracks.Positions

/-! # Matching addresses on shared sides and disjoint addresses on opposite sides -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}

abbrev Style := Bool → Bool
def style (c : Pt) : Style := fun a => decide (atAxis c a % 2 = 1)
def color (w : Style) (p : Dir) : Dir := (p.1,p.2 ^^ w p.1)
def tagged (w : Style) : Source → Source
  | .inl (p,i) => .inl (color w p,i)
  | .inr (p,i) => .inr (color w p,i)
def pos (w : Style) (s : Source) := slots.lane (tagged w s)
def site (w : Style) (p : Dir) (i : Index) := pos w (.inl (p,i))

variable {j t : Test} {s u : Source} {w v : Style}
@[simp] lemma recolor (w : Style) (p : Dir) : color w (color w p) = p := by
  rcases p with ⟨a,b⟩
  simp [color]
@[simp] lemma restore (w : Style) (s : Source) : tagged w (tagged w s) = s := by
  rcases s with ⟨p,i⟩|⟨p,i⟩ <;> simp [tagged]

lemma same_pos (h : pos w s = pos w u) : s = u := by
  have v := slots.indexed h
  exact (restore w s).symm.trans ((congrArg (tagged w) v).trans (restore w u))

lemma same_site (w : Style) (p : Dir) : Function.Injective (site w p) := by
  intro i j h
  exact (Prod.mk.inj (Sum.inl.inj (same_pos h))).2

lemma center (w : Style) (s : Source) : 40*B ≤ pos w s ∧ pos w s ≤ 42*B :=
  slots.center _
lemma even_pos (w : Style) (s : Source) : pos w s % 2 = 0 := slots.even _

lemma flip_style (c : Pt) (p : Dir) :
    style (neighbor c p) p.1 = !style c p.1 := by
  rcases p with ⟨a,b⟩
  apply Bool.eq_iff_iff.mpr
  cases b <;> simp [neighbor,style,step] <;> omega

lemma share_color (c : Pt) (p : Dir) :
    color (style (neighbor c p)) (opposite p) = color (style c) p := by
  simp only [color,opposite,flip_style]
  cases p.2 <;> cases style c p.1 <;> rfl

lemma shared_site (c : Pt) (p : Dir) (i : Index) :
    site (style (neighbor c p)) (opposite p) i = site (style c) p i := by
  simp only [site,pos,tagged,share_color]

lemma own_site {i j : Index} (h : site w p i = site w q j) : p = q :=
  (Prod.mk.inj (Sum.inl.inj (same_pos h))).1


end Gibbs.Tracks
