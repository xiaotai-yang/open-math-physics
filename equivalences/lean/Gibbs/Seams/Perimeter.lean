import Gibbs.Seams.Smooth

/-! # Transmit old boundary bits unless both neighboring cells were deleted -/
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

lemma aligned.move (j : aligned n P e)
    (i : P.retains (lip (length (n+1)) e b (length n*digit (tag e) u+x)))
    (l : 0 ≤ x) (h : x < length n) (v : 0 ≤ t) (k : t < length n) (s : Bool) :
    P.within (!e.1) (length (n+1)*atAxis (endAt e s) (!e.1) + (length n*digit (tag e) u+t)) := by
  have y := i (!e.1)
  rw [lip_formula,show atAxis (point e.1 _ _) (!e.1) = _ from second ..] at y
  rw [endAt,show atAxis (point e.1 (e.2.2-up s) e.2.1) (!e.1) = _ from second ..]
  exact (j u).moves y (by omega) (by omega) (by omega) (by omega)

lemma dichotomy (j : straight (length (n+1)) P e) (m : aligned n P e) (b : Bool) (u : Index) :
    exposedSlot n P e b u ∨ deletedSlot n P e u := by
  by_cases h : deletedSlot n P e u
  · exact .inr h
  unfold deletedSlot at h
  push Not at h
  obtain ⟨t,x,a,r,i⟩ := h
  left
  intro z v
  rw [viewAt,Pane.local_clip,viewAt]
  intro y
  rw [view_axis,view_axis]
  rcases Bool.eq_or_eq_not y e.1 with f|f
  · rw [f]
    have k := face_in large (bound (tag e) u).1 (bound (tag e) u).2 (side e b)
    have o := sub _ v k
    rw [← next] at o
    have l := o.axis e.1
    rw [view_axis] at l
    exact j.move (len_pos _) i l.1 l.2 b
  rw [f,face,side]
  dsimp only
  rw [show atAxis (point e.1 (wall N b) (digit (tag e) u)) (!e.1) = _ from second ..]
  exact m.move i a r (v.axis _).1 (v.axis _).2 b

theorem perimeter (h : A.Valid n (endAt e b)) (k : A.damage (endAt e b) = ∅)
    (j : straight (length (n+1)) A.box e) (m : aligned n A.box e) :
    A.request n (endAt e b) (side e b) (trim A n e) := by
  refine ⟨by rw [k];apply automatic,fun l => ?_,fun l i => ?_⟩
  · rw [tint]
    exact fun u => available h k l (dichotomy j m b u)
  rw [tint]
  exact old_total h k l i (j.full i)

end Gibbs.Seams
