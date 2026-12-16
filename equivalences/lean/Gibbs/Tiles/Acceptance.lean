import Gibbs.Tiles.Sew
import Gibbs.Tiles.Board

/-! # Acceptance of raw cells and recovery of a sewn block -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}

abbrev Clip := Pt → Prop
def viewAt (L : ℤ) (c : Pt) (Q : Clip) : Clip := fun z => Q (tile L c z)
def Good (n : ℕ) (w : Style) (g : Gate) (Q : Clip) (f : Canvas) :=
  ∀ z, Rect 0 (length n) z → Q z → (board n w g z).ok (ports f z)
def All : Clip := fun _ => True
def Occupies (n : ℕ) (Q : Clip) := ∀ c, Rect 0 (length n) c → Q c

variable {Q U : Clip}

lemma Good.restrict_to (k : Good n w g Q f)
    (h : ∀ z, Rect 0 (length n) z → U z → Q z) : Good n w g U f :=
  fun _ i v => k _ i (h _ i v)

lemma Good.whole (k : Good n w g Q f) (h : Occupies n Q) : Good n w g All f :=
  k.restrict_to fun _ i _ => h _ i

lemma Good.child (k : Good (n+1) w g Q f) (h : Rect 0 N c) :
    Good n (style c) (device w g c) (viewAt (length n) c Q) (restrict (length n) f c) := by
  intro z i j
  rw [restrict_at,← Tiles.child w g _ i]
  exact k _ (by rw [next];exact sub _ i h) j

lemma sewn_ports (a : Fits L K c (F c)) (i : Rect 0 L z) :
    ports (sew L K F) (tile L c z) = ports (F c) z := by
  rw [← restrict_at]
  exact funext fun p => piecewise a (tap_cover i p)

theorem build_parent (h : ∀ c, Rect 0 N c →
    Fits (length n) K c (F c) ∧ Good n (style c) (device w g c) (viewAt (length n) c Q) (F c)) :
    Good (n+1) w g Q (sew (length n) K F) := by
  intro z i j
  rw [next] at i
  have e := spot_in (len_pos n) z
  obtain ⟨a,b⟩ := h _ (over (len_pos _) i)
  have t := b _ e (show Q (tile _ _ _) by rw [tile_div];exact j)
  rw [board]
  rw [← sewn_ports a e,tile_div] at t
  exact t


end Gibbs.Tiles
