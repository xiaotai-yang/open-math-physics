import Gibbs.Tracks.Tips

/-! # Only data inputs reach the outside of a tile -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def wall (m : ℤ) (a : Bool) := if a then m-1 else 0
def face (m : ℤ) (p : Dir) (y : ℤ) := point p.1 (wall m p.2) y
def rim (m : ℤ) (p : Dir) (y : ℤ) : Edge := (p.1,y,if p.2 then m else 0)
@[simp] lemma to_face (m : ℤ) (p : Dir) (y : ℤ) : tap (face m p y) p = rim m p y := by
  rcases p with ⟨a,b⟩
  cases b <;> simp [tap,face,rim,wall,up]

lemma wall_out (p : Dir) (y : ℤ) : Outside (face N p y) p := by
  have := plenty
  rw [Outside,face,first]
  unfold N wall
  split <;> omega

lemma reach_side : Feed w s (rim N p y) ↔ fromSide s = p ∧ y = pos w s ∧ ¬guard s := by
  have := plenty
  rw [← to_face,(wall_out _ _).ray,onRay,face,second,first]
  unfold lower upper wall N up
  by_cases e : guard s <;> rcases Bool.eq_false_or_eq_true p.2 with f|f <;>
    simp [e,f] <;> omega

lemma no_side (t : Test) (p : Dir) (y : ℤ) : ¬Rail t (rim N p y) := by
  rw [← to_face]
  exact (wall_out _ _).no_loop _ _

lemma data_wire (w : Style) (p : Dir) (i : Index) :
    Feed w (.inl (p,i)) (rim N p (site w p i)) :=
  reach_side.mpr ⟨rfl,rfl,fun h => h⟩

lemma side_source (v : used g s) (h : Feed w s (rim N p y)) :
    g.live p ∧ ∃ i, s = .inl (p,i) ∧ y = site w p i := by
  obtain ⟨rfl,l,o⟩ := reach_side.mp h
  rcases s with ⟨q,i⟩|u
  · exact ⟨v,i,rfl,l⟩
  · exact (o trivial).elim

lemma inside_site (w : Style) (p : Dir) (i : Index) :
    0 ≤ site w p i ∧ site w p i < N := by
  have := plenty
  have := center w (.inl (p,i))
  unfold N site
  omega


end Gibbs.Tracks
