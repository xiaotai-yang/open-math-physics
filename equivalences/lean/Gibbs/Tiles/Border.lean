import Gibbs.Tiles.Realization

/-! # A live boundary wire must lead to a live port -/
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

lemma face_tile (p : Dir) (x r L M : ℤ) :
    face (L*M) p (L*x+r) = tile L (face M p x) (face L p r) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> simp [face,point,wall,tile,mul_sub]

lemma face_in (j : 0 < L) (l : 0 ≤ x) (r : x < L) (p : Dir) :
    Rect 0 L (face L p x) := by
  rw [face,onAxis]
  unfold wall
  split <;> omega

lemma face_live (l : 0 ≤ x) (r : x < length n)
    (a : (board n w g (face (length n) p x)).live p) : g.live p := by
  induction n generalizing w g x with
  | zero => exact a
  | succ n ih =>
    let v := x / length n
    let u := x % length n
    have e : length n * v + u = x := Int.mul_ediv_add_emod _ _
    have b := Int.emod_nonneg x (len_pos n).ne'
    have m := Int.emod_lt_of_pos x (len_pos n)
    rw [next,← e,face_tile,child _ _ _ (face_in (len_pos _) b m _)] at a
    have y := ih b m a
    rw [live_iff,to_face,side_live] at y
    exact y.1

lemma exposed (i : Rect 0 (length n) c) (a : (board n w g c).live p)
    (v : Outer (length n) (tap c p)) : g.live p := by
  have j := i.cross p.1
  exact face_live j.1 j.2 (by rw [← rim_of_outer i v];exact a)

lemma Good.adjust (a : Good n w g Q f)
    (h : ∀ p, g.live p → On (length n) (border (length n) f p) (T p)) :
    Good n w g Q (inject (length n) T f) := by
  intro c i q
  refine (a _ i q).change fun p l => ?_
  by_cases j : Outer (length n) (tap c p)
  · rw [ports,ports,is_rim i j,inject_rim (len_pos _)]
    exact h p (exposed i l j) _ (i.cross p.1).1 (i.cross p.1).2
  exact (if_neg j).symm

lemma inject_exact (n : ℕ) (T : Dir → Tape) (f : Canvas) :
    Exact n T (inject (length n) T f) :=
  fun _ _ _ _ => inject_rim (len_pos _) _ _ _ _

end Gibbs.Tiles
