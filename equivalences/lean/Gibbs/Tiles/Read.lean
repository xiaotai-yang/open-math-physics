import Gibbs.Tiles.Acceptance
import Gibbs.Words.Canonical
import Gibbs.Circuit.Template

/-! # Factor a boundary reading through the child readings -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
namespace Gibbs.Tiles
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K A : Edge → Tape} {F : Pt → Canvas}

def shrink (n : ℕ) (f : Canvas) : Canvas :=
  fun e => Words.read n (tag e) (extract (length n) f e)
def read (n : ℕ) (w : Style) (f : Canvas) : Ports :=
  fun p => Words.read n (color w p) (border (length n) f p)
def pieceEdge (w : Style) (p : Dir) (i : Index) := rim N p (site w p i)

lemma level0 (w : Style) (f : Canvas) : read 0 w f = ports f (0,0) := by
  funext p
  rw [read,Words.read,border,len_zero,ports]
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [rim,tap,cross,atAxis,up]

lemma read_child (n : ℕ) (f : Canvas) (c : Pt) :
    read n (style c) (restrict (length n) f c) = ports (shrink n f) c := by
  funext p
  rw [read,ports,shrink,tag_tap,restrict_rim]

lemma sub_tape (w : Style) (n : ℕ) (p : Dir) (i : Index) (f : Canvas) :
    batch n (color w p) (border (length (n+1)) f p) i =
      extract (length n) f (pieceEdge w p i) := by
  funext t
  rw [batch,piece,border,extract,pieceEdge,at_site,line_rim,next]

lemma sub_shares (w : Style) (n : ℕ) (f : Canvas) (p : Dir) :
    shares n (color w p) (border (length (n+1)) f p) = output w (shrink n f) p := by
  funext i
  rw [shares,sub_tape,pieceEdge,output,shrink,tag_rim w]

lemma read_step (n : ℕ) (w : Style) (f : Canvas) :
    read (n+1) w f = majority w (shrink n f) := by
  funext p
  rw [read,Words.read,majority,← sub_shares]
  rfl

def Accurate (n : ℕ) (w : Style) (g : Gate) (f : Canvas) : Prop :=
  g.ok (read n w f) ∧ ∀ p, g.live p →
    Word n (color w p) (border (length n) f p) (read n w f p)


end Gibbs.Tiles
