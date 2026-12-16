import Gibbs.Pruning.Uniform

/-! # Read an active parent even in the presence of missing children -/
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

def Sound (n : ℕ) (w : Style) (g : Gate) (Q : Clip) (D : Finset Pt) (f : Canvas) :=
  ∀ c, Rect 0 N c → c ∉ D →
    Good n (style c) (device w g c) (viewAt (length n) c Q) (restrict (length n) f c)

lemma Sound.valid (a : Sound n w g P.retains D f) (h : Active n w P.retains)
    (i : Intact (P.full (length (n+1))) c) (v : c ∉ D) :
    Accurate n (style c) (device w g c) (restrict (length n) f c) :=
  ((a _ i.1 v).whole (h.occupies i)).accurate

lemma Sound.guard_zero (a : Sound n w g P.retains D f) (h : Active n w P.retains)
    (l : guard s) (v : s ∉ mark w D) : shrink n f (entry w s) = 0 := by
  rcases binary (shrink n f (entry w s)) with r|r
  · exact r
  exfalso
  apply h.locked s
  have k := a.valid h (inward_intact w s _) (fun t => v (marked t (inward_ray _ l)))
  have y := k.pass (feed_live (pin_used _ l) (inward_ray _ l))
  rw [inward_at,Carries,r] at y
  have j := a _ (tip_inside w s) (fun t => v (marked t (tip_ray l)))
  rw [at_tip l] at j
  exact ⟨_,y,_,j,by rw [restrict_rim];exact On.refl _ _⟩

lemma Sound.seen (a : Sound n w g P.retains D f) (h : Active n w P.retains) :
    Seen w g (P.full (length (n+1))) D (shrink n f) := by
  refine ⟨fun c i j => ?_,fun _ l v => a.guard_zero h l v⟩
  rw [← read_child]
  exact (a.valid h i j).1

def decoded (n : ℕ) (w : Style) (g : Gate) (f : Canvas) : Ports := label w g (shrink n f)

theorem Sound.agree (a : Sound n w g P.retains D f) (h : Active n w P.retains)
    (d : Small D) (l : g.live p) (r : P.full (length (n+1)) p) :
    Words.read (n+1) (color w p) (border (length (n+1)) f p) = decoded n w g f p := by
  change Tiles.read (n+1) w f p = _
  rw [read_step]
  exact (a.seen h).decode d.1 l r

end Gibbs.Pruning
