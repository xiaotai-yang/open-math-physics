import Gibbs.Tiles.Impose

/-! # Each live strand receives a valid child word -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}

def Strands (n : ℕ) (w : Style) (g : Gate) (T : Dir → Tape) :=
  ∀ p, g.live p → ∀ i, Word n (tag (pieceEdge w p i)) (piece n (T p) (site w p i))
    (prescribed n w T p i)

lemma Preset.strands (h : Preset (n+1) w g T m) : Strands n w g T :=
  fun _ l => h.segment l

def Sends (n : ℕ) (K : Edge → Tape) (f : Canvas) (w : Style) (g : Gate) :=
  ∀ e, Connected w g e → Word n (tag e) (K e) (f e)

lemma patched (h : Strands n w g T) (v : Sends n K f w g)
    (r : output w f = prescribed n w T) (i : Rect 0 N c)
    (a : (device w g c).live p) :
    Word n (tag (tap c p)) (patch n T K (tap c p)) (f (tap c p)) := by
  by_cases e : Outer N (tap c p)
  · have u := is_rim i e
    rw [live_iff,u,side_live] at a
    obtain ⟨l,j,s⟩ := a
    rw [u,s,patch_rim]
    have y := h p l j
    rw [← r] at y
    exact y
  rw [patch,if_neg e]
  exact v _ a

def packets (n : ℕ) (f : Canvas) : Edge → Tape := fun e => regular n (tag e) (f e)

lemma packets_send (n : ℕ) (f : Canvas) (w : Style) (g : Gate) :
    Sends n (packets n f) f w g := fun _ _ => regular_word _ _ _

def atCell (K : Edge → Tape) (c : Pt) : Dir → Tape := fun p => K (tap c p)

lemma cell_preset (h : Strands n w g T) (v : Sends n K f w g)
    (r : output w f = prescribed n w T) (i : Rect 0 N c) (a : (device w g c).ok (ports f c)) :
    Preset n (style c) (device w g c) (atCell (patch n T K) c) (ports f c) := by
  refine ⟨a,fun p l => ?_⟩
  rw [← tag_tap]
  exact patched h v r i l

end Gibbs.Tiles
