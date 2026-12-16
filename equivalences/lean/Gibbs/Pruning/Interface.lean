import Gibbs.Pruning.Infer

/-! # Sufficient data on each side of a parent -/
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

def Legal (n : ℕ) (p : Dir) (v : Tape) :=
  ∀ i, Word n (nextTag p) (batch n p v i) (shares n p v i)

structure Demand (n : ℕ) (w : Style) (g : Gate) (P : Pane)
    (D : Finset Pt) (f : Canvas) (p : Dir) (v : Tape) : Prop where
  avoid : Avoids n w D p v
  legal : g.live p → Legal n (color w p) v
  match_bit : g.live p → Active n w P.retains →
    Encodes (shares n (color w p) v) (decoded n w g f p)

lemma Demand.of_word {x : 𝔹} (b : Avoids n w D p v) (a : Word (n+1) (color w p) v x)
    (h : g.live p → Active n w P.retains → x = decoded n w g f p) :
    Demand n w g P D f p v := by
  rw [Word] at a
  exact ⟨b,fun _ => a.2,fun i j => (h i j) ▸ a.1⟩

theorem Sound.repair (a : Sound n w g P.retains D f) (d : Small D)
    (h : ∀ p, Demand n w g P D f p (T p)) :
    ∃ u, Good (n+1) w g P.retains u ∧ Exact (n+1) T u ∧ Blanked n D u := by
  apply fill_parent d (fun p => (h p).avoid)
  · intro p l i
    rw [pieceEdge,tag_rim w]
    exact (h p).legal l i
  · intro i
    exact ⟨_,(a.seen i).label_ok d.1,fun p l => (h p).match_bit l i⟩

lemma Sound.intact (a : Sound n w g P.retains ∅ f)
    (v : Active n w P.retains) (r : P.full (length (n+1)) p) (l : g.live p) :
    Encodes (shares n (color w p) (border (length (n+1)) f p)) (decoded n w g f p) := by
  rw [sub_shares]
  exact (a.seen v).clean l r

end Gibbs.Pruning
