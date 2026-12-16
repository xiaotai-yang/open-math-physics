import Gibbs.Tracks.Ports

/-! # Only straight rays extend into an outer strip -/
noncomputable section
open Finset Gibbs.Relay
open scoped Classical
namespace Gibbs.Tracks
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {a b : Bool} {e : Edge}
variable {j t : Test} {s u : Source} {w v : Style}

def Outside (c : Pt) (p : Dir) :=
  if p.2 then 75*B < atAxis c p.1 else atAxis c p.1 < 25*B

lemma Outside.away (h : Outside c p) :
    atAxis c p.1 < 25*B ∨ 75*B < atAxis c p.1 := by
  unfold Outside at h
  split at h <;> tauto

lemma Outside.no_loop (h : Outside c p) (t : Test) (q : Dir) : ¬Rail t (tap c q) := by
  intro e
  have := e.window
  have := columns t
  have := plenty
  have d := h.away
  unfold atAxis at d
  split at d <;> omega

lemma Outside.parallel (h : Outside c p) (a : Feed w s (tap c q)) :
    q.1 = p.1 ∧ cross c p.1 = pos w s := by
  have v : cross c q.1 = pos w s := a.1
  have n := center w s
  have d := h.away
  have := plenty
  have y : q.1 = p.1 := by
    by_contra e
    have t : (!q.1) = p.1 := by revert e; cases q.1 <;> cases p.1 <;> decide
    rw [cross,t] at v
    omega
  exact ⟨y,y ▸ v⟩

def onRay (w : Style) (s : Source) (c : Pt) (p q : Dir) :=
  q.1 = p.1 ∧ fromSide s = p ∧ cross c p.1 = pos w s ∧
  lower s ≤ atAxis c p.1 + up q.2 ∧ atAxis c p.1 + up q.2 ≤ upper s

lemma highlow (a : Bool) : 0 ≤ up a ∧ up a ≤ 1 := by cases a <;> simp [up]

lemma Outside.ray (h : Outside c p) : Feed w s (tap c q) ↔ onRay w s c p q := by
  have e : q.1 ≠ p.1 → (Feed w s (tap c q) ↔ onRay w s c p q) :=
    fun v => ⟨fun j => (v (h.parallel j).1).elim,fun j => (v j.1).elim⟩
  by_cases j : q.1 = p.1
  · have a := highlow q.2
    have g := plenty
    have l := low_bound s
    have r := high_bound s
    have t := center w s
    simp only [Feed,tap,onRay,j,true_and,eq_self]
    have k : ∀ z : Dir, z = p ↔ z.1 = p.1 ∧ z.2 = p.2 := fun _ => Prod.ext_iff
    rw [k (fromSide s)]
    unfold Outside at h
    unfold lo hi bot top
    cases i : p.1 <;> cases o : p.2 <;> simp only [i,o,Bool.false_eq_true,if_true,if_false] at h <;>
      cases (fromSide s).1 <;> cases (fromSide s).2 <;> simp <;> omega
  · exact e j


end Gibbs.Tracks
