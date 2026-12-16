import Gibbs.Circuit.Closure

/-! # The sum along a sound loop is the prescribed test -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

lemma Sound.diff (v : Sound w g f t) (l : 25*B < y) (r : y < 75*B) :
    f (true,col t,y) + f (true,col t,y+1) = addAt w g (across f t w) t y := by
  have h : Rail t (tap (col t,y) south) := by
    rw [down,loop_v]
    exact ⟨Or.inl rfl,l,r.le⟩
  have j : Rail t (tap (col t,y) north) := by
    rw [high,loop_v]
    exact ⟨Or.inl rfl,by dsimp;omega,by dsimp;omega⟩
  have u := update (v (col t) y le_rfl (by omega) l.le r.le)
    (by decide : south ≠ north) h j
  rw [change_across,ports,ports,down,high] at u
  exact u

lemma Sound.check (v : Sound w g f t) : Relay.check g (across f t w) t = 0 := by
  have := plenty
  let u (y) := f (true,col t,y)
  let a := across f t w
  have e : u (25*B+1) + tally w g a t (25*B+1) = u (75*B) + tally w g a t (75*B) := by
    refine along (fun y => u y + tally w g a t y) (by omega) ?_
    intro y l r
    apply eq_of_double
    dsimp only [u]
    rw [add_add_add_comm,v.diff l r,tally_step]
    exact double _
  rw [entry _ _ _ _ (by omega),exit_tally _ _ _ _ (by omega),
    show u (25*B+1) = u (75*B) from v.ends] at e
  exact (add_left_cancel e).symm


end Gibbs.Circuit
