import Gibbs.Seams.Lip

/-! # A surviving full slot carries a valid word on the original seam -/
noncomputable section
open Gibbs.Words
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Circuit
open scoped Classical
open Gibbs.Tiles
open Gibbs.Pruning
namespace Gibbs.Seams
local notation "𝔹" => ZMod 2
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f : Canvas}
  {L M t r x : ℤ} {a b : Bool} {e : Edge} {i j n k : ℕ}
variable {K : Edge → Tape} {F : Pt → Canvas}
variable {T : Dir → Tape} {m : Ports} {Q : Clip}
variable {s u : Source} {D : Finset Pt} {R : Dir → Prop} {v : Tape}
variable {P : Pane}
variable {E : Finset Pt} {U : Pane} {b₀ : Canvas} {g₀ : Gate} {w₀ : Style}
variable {A : Plan}

variable {u : Index}

lemma whole_slot (h : Pruning.Sound n w g Q ∅ f) (l : g.live p)
    (k : Occupies n (viewAt (length n) (face N p (site w p u)) Q)) :
    Word n (nextTag (color w p)) (batch n (color w p) (border (length (n+1)) f p) u)
      (shares n (color w p) (border (length (n+1)) f p) u) := by
  have i := ((h _ (rim_face _ _ _) (notMem_empty _)).whole k).accurate.pass (child_live l _ _)
  rw [to_face,Carries,tag_rim w] at i
  rw [sub_shares,sub_tape,pieceEdge,output]
  exact i

lemma natural {v z : Tape} {u : Index}
    (j : On (length n) (batch n p v u) z) {x : 𝔹} (k : Word n (nextTag p) z x) :
    Word n (nextTag p) (batch n p v u) (shares n p v u) := by
  have e := k.change j.symm
  rw [shares,e.value]
  exact e

lemma available (h : A.Valid n (endAt e b)) (j : A.damage (endAt e b) = ∅)
    (l : (A.gate (endAt e b)).live (side e b))
    (k : exposedSlot n A.box e b u ∨ deletedSlot n A.box e u) :
    Word n (nextTag (tag e)) (batch n (tag e) (trim A n e) u) (shares n (tag e) (trim A n e) u) := by
  rcases k with m|m
  · have a := h.2
    rw [j] at a
    have r := whole_slot (p := side e b) (u := u) a l (by rw [← at_site,tint];exact m)
    rw [tint,Plan.prior,restrict_rim,back_tap] at r
    exact natural (slot_keep m) r
  · exact natural (slot_drop m) (Word.zero _ _)

end Gibbs.Seams
