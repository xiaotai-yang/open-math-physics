import Gibbs.Tiles.Read

/-! # Exact decoding on any whole tile -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}

def Carries (n : ℕ) (f : Canvas) (e : Edge) :=
  Word n (tag e) (extract (length n) f e) (shrink n f e)

lemma Accurate.pass (a : Accurate n (style c) g (restrict (length n) f c))
    (l : g.live p) : Carries n f (tap c p) := by
  have t := a.2 p l
  rw [read_child,restrict_rim,← tag_tap] at t
  exact t

lemma rim_face (w : Style) (p : Dir) (i : Index) :
    Rect 0 N (face N p (site w p i)) := by
  have := inside_site w p i
  have := large
  rw [face,onAxis]
  unfold wall
  split <;> omega

lemma child_live (h : g.live p) (w : Style) (i : Index) :
    (device w g (face N p (site w p i))).live p := by
  rw [live_iff,to_face,side_live]
  exact ⟨h,i,rfl⟩

lemma Accurate.step (a : ∀ c, Rect 0 N c →
    Accurate n (style c) (device w g c) (restrict (length n) f c)) :
    Accurate (n+1) w g f := by
  have k : Correct w g ∅ (shrink n f) := by
    intro c j _
    rw [← read_child]
    exact (a c j).1
  rw [Accurate,read_step]
  refine ⟨k.exact.1,fun p h => from_shares (k.exact.2 p h) ?_⟩
  intro i
  have r := (a _ (rim_face w p i)).pass (child_live h _ _)
  rw [to_face,Carries,tag_rim w] at r
  rw [sub_tape,pieceEdge,output]
  exact r

theorem Good.accurate (a : Good n w g All f) : Accurate n w g f := by
  induction n generalizing w g f with
  | zero =>
    have h : Rect 0 (length 0) (0,0) := by rw [len_zero];unfold Rect;dsimp;omega
    refine ⟨by rw [level0];exact a _ h trivial,fun _ _ => rfl⟩
  | succ n ih => exact Accurate.step fun _ i => ih (a.child i)


end Gibbs.Tiles
