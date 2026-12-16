import Gibbs.Pruning.Interior

/-! # In an active tile the guard constraints agree all along each side -/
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

lemma Active.identical (h : Active n w P.retains) (e : fromSide u = fromSide s)
    (a : Allows n w P.retains s) : Allows n w P.retains u := by
  obtain ⟨v,k,f,r,b⟩ := a
  refine ⟨v,?_,f,?_,by rw [e];exact b⟩
  · rw [entry,tag_tap,tip_style,e]
    rw [entry,tag_tap,tip_style] at k
    exact k
  rw [tip_style,e]
  rw [tip_style] at r
  apply r.restrict_to
  intro z i y
  rw [viewAt,h.tip_check i]
  rw [viewAt,h.tip_check i,e] at y
  exact y

lemma Active.locked (h : Active n w P.retains) (s : Source) :
    ¬Allows n w P.retains s :=
  fun k => h ⟨fromSide s,fun _ _ i => h.identical i k⟩

def inward (w : Style) (s : Source) := neighbor (tip w s) (opposite (fromSide s))

lemma inward_at (w : Style) (s : Source) :
    tap (inward w s) (fromSide s) = entry w s := by
  simpa only [back] using peer (tip w s) (opposite (fromSide s))

lemma inward_intact (w : Style) (s : Source) (R : Dir → Prop) : Intact R (inward w s) := by
  have := plenty
  simp only [inward,neighbor,tip,opposite,first,second]
  apply strip (center w s) (l := 10*B+1) (r := 90*B)
  · unfold level step;cases (fromSide s).2 <;> simp
    omega
  · unfold level step;cases (fromSide s).2 <;> simp
    omega
  · omega
  · unfold N;omega
  · exact .inr (by omega)
  · exact .inr le_rfl

lemma inward_ray (w : Style) (i : guard s) :
    Feed w s (tap (inward w s) (fromSide s)) := by rw [inward_at];exact tip_ray i

end Gibbs.Pruning
