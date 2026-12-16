import Gibbs.Pruning.Fill

/-! # Axis-aligned rectangles of surviving checks -/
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

structure Pane where
  lo : Bool → ℤ
  hi : Bool → ℤ

namespace Pane
variable {P : Pane}
def within (P : Pane) (a : Bool) (x : ℤ) := P.lo a ≤ x ∧ x < P.hi a
def retains (P : Pane) : Clip := fun z => ∀ a, P.within a (atAxis z a)
def localize (P : Pane) (L : ℤ) (c : Pt) : Pane where
  lo a := P.lo a - L * atAxis c a
  hi a := P.hi a - L * atAxis c a
def full (P : Pane) (L : ℤ) (p : Dir) :=
  if p.2 then L ≤ P.hi p.1 else P.lo p.1 ≤ 0
def past (P : Pane) (L : ℤ) (p : Dir) :=
  if p.2 then P.hi p.1 ≤ L * (90*B) else L * (10*B+1) ≤ P.lo p.1

@[simp] lemma local_clip (P : Pane) (L : ℤ) (c : Pt) :
    (P.localize L c).retains = viewAt L c P.retains := by
  funext z
  apply propext
  simp only [retains,viewAt,within,localize,view_axis]
  exact forall_congr' fun _ => by omega

lemma span (P : Pane) (a : Bool) (L x r : ℤ)
    (m : L*x + r < L*(x+1)) (o : 0 ≤ r)
    (l : P.lo a ≤ L*x) (h : L*(x+1) ≤ P.hi a) : P.within a (L*x+r) := by
  unfold within
  omega

lemma bounds (l : 0 ≤ t) (h : t < L) (x : ℤ) :
    L*x ≤ L*x+t ∧ L*x+t < L*(x+1) := by rw [mul_add,mul_one];omega

lemma beyond (k : P.past (length n) p) (v : atAxis c p.1 = level p.2)
    (i : Rect 0 (length n) z) : ¬P.retains (tile (length n) c z) := by
  intro j
  have a := j p.1
  have y := i.axis p.1
  rw [within,view_axis,v] at a
  have b := bounds y.1 y.2 (level p.2)
  unfold level at b a
  unfold past at k
  cases h : p.2 <;> simp only [h,Bool.false_eq_true,↓reduceIte] at k a b <;> omega

lemma absent_tip (w : Style) (k : P.past (length n) p) :
    Released n w P.retains p := by
  intro s _ e
  apply Allows.deleted
  exact fun _ i => beyond k (by rw [tip,e,first]) i

end Pane

end Gibbs.Pruning
