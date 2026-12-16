import Gibbs.Tiles.Division
import Gibbs.Tracks.Sides

/-! # Coordinates of raw edge bits along a coarse boundary -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}

def push (L : ℤ) (c : Pt) (e : Edge) : Edge :=
  (e.1,L*cross c e.1+e.2.1,L*atAxis c e.1+e.2.2)
def restrict (L : ℤ) (f : Canvas) (c : Pt) : Canvas := fun e => f (push L c e)
def line (L : ℤ) (e : Edge) (y : ℤ) : Edge := (e.1,L*e.2.1+y,L*e.2.2)
def extract (L : ℤ) (f : Canvas) (e : Edge) (y : ℤ) := f (line L e y)
def border (L : ℤ) (f : Canvas) (p : Dir) (y : ℤ) := f (rim L p y)

def Cover (L : ℤ) (e : Edge) := 0 ≤ e.2.1 ∧ e.2.1 < L ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ L

lemma tap_cover (h : Rect 0 L c) (p : Dir) : Cover L (tap c p) := by
  have := h.axis p.1
  have := h.cross p.1
  have := highlow p.2
  unfold Cover tap
  dsimp only
  omega

lemma push_tap (L : ℤ) (c z : Pt) (p : Dir) :
    push L c (tap z p) = tap (tile L c z) p := by
  simp only [push,tap,view_axis,view_cross,add_assoc]

lemma restrict_at (L : ℤ) (c z : Pt) (f : Canvas) :
    ports (restrict L f c) z = ports f (tile L c z) := by
  funext p;rw [ports,restrict,push_tap,ports]

lemma push_rim (L : ℤ) (c : Pt) (p : Dir) (t : ℤ) :
    push L c (rim L p t) = line L (tap c p) t := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [push,tap,rim,line,up,mul_add]

lemma restrict_rim (L : ℤ) (c : Pt) (f : Canvas) (p : Dir) :
    border L (restrict L f c) p = extract L f (tap c p) := by
  funext t;rw [border,restrict,push_rim,extract]

lemma line_rim (L M : ℤ) (p : Dir) (x t : ℤ) :
    line L (rim M p x) t = rim (L*M) p (L*x+t) := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [line,rim]

lemma nested (L M : ℤ) (f : Canvas) (c d : Pt) :
    restrict L (restrict (L*M) f c) d = restrict L f (tile M c d) := by
  funext e
  simp [restrict,push,view_axis,view_cross,mul_add,mul_assoc,add_assoc]


end Gibbs.Tiles
