import Gibbs.Seams.Whole

/-! # When the outside side is full, active parents retain all the data slots -/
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

lemma terminal_intact (w : Style) (u : Index) (r : R p) :
    Intact R (face N p (site w p u)) := by
  have := plenty
  have a := center w (.inl (p,u))
  refine ⟨rim_face _ _ _,fun q => ?_⟩
  by_cases e : q = p
  · exact Or.inl (e.symm ▸ r)
  right
  unfold insideTip face site
  rcases Bool.eq_or_eq_not q.1 p.1 with k|k
  · rw [k,first]
    have j : q.2 ≠ p.2 := fun y => e (Prod.ext k y)
    unfold N wall
    cases v : q.2 <;> cases t : p.2 <;> simp [v,t] at j ⊢ <;> omega
  rw [k,show atAxis (point p.1 (wall N p.2) (pos w (.inl (p,u)))) (!p.1) =
    pos w (.inl (p,u)) from second ..]
  split <;> omega

def clear (n : ℕ) (P : Pane) (e : Edge) (b : Bool) :=
  (P.localize (length (n+1)) (endAt e b)).full (length (n+1)) (side e b)

lemma old_total (h : A.Valid n (endAt e b)) (j : A.damage (endAt e b) = ∅)
    (l : (A.gate (endAt e b)).live (side e b))
    (a : Active n (style (endAt e b)) (A.crop n (endAt e b)).retains)
    (r : clear n A.box e b) :
    Encodes (shares n (tag e) (trim A n e)) (A.value n (endAt e b) (side e b)) := by
  have d := h.2
  rw [j] at d
  have k := d.intact a r l
  rw [tint,Plan.prior,restrict_rim,back_tap] at k
  have v (i : Index) : exposedSlot n A.box e b i := by
    have t := a.occupies (terminal_intact (style (endAt e b)) i r)
    rw [← at_site,tint] at t
    exact t
  have y : shares n (tag e) (trim A n e) =
      shares n (tag e) (extract (length (n+1)) A.old e) :=
    funext fun i => (slot_keep (v i)).read _
  rw [y]
  exact k

end Gibbs.Seams
