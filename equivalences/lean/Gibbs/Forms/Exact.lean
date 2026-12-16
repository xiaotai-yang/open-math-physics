import Gibbs.Forms.Contract

/-! # Ordinary exactness and exactness with a support bound -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

def Single (W : Box d) (I : Finset (Fin d)) := ∀ i ∈ I, ∃ b, Based (W i) b
def InBall (z : Site d) (a : ℕ) (f : Field d) := ∀ x, f x ≠ 0 → Near a z x
def Long (W : Box d) (I : Finset (Fin d)) (z : Site d) (a : ℕ) :=
  ∀ i ∈ I, ∃ b, (W i).vertex b ∧ ¬(z i - a ≤ b ∧ b ≤ z i + a)

theorem exactness (q : Single W I) (p : Typed W I (r+1) f) (e : diff W I f = 0) :
    ∃ g, Typed W I r g ∧ diff W I g = f := by
  have v : Plan W I r 0 (fun _ _ => True) := by
    refine ⟨trivial,?_⟩
    intro _ _ i a h u j _
    obtain ⟨t,b⟩ := q i a
    exact ⟨Rule.full t,trivial,fun _ _ => trivial,fun _ o => odd_removed a u j b o⟩
  obtain ⟨g,u,_,l⟩ := v.solve p e trivial (by
    intro x w t
    have h : I.filter (fun i => x i % 2 = 1) = ∅ := filter_eq_empty_iff.mpr
      fun _ a m => by have := t _ a;omega
    rw [degree,h,card_empty] at w
    omega)
  exact ⟨g,u,l⟩

lemma InBall.add (p : InBall z a f) (q : InBall z a g) : InBall z a (f+g) := by
  intro x h
  by_cases b : f x = 0
  · exact q x (fun l => h (by rw [Pi.add_apply,b,l,add_zero]))
  exact p x b

lemma InBall.next (p : InBall z a f) : InBall z (a+1) f :=
  fun _ i => (p _ i).mono (by omega)

lemma InBall.deriv (p : InBall z a f) : InBall z (a+1) (diff W I f) := by
  intro x h
  obtain ⟨_,_,u⟩ := diff_use h
  obtain ⟨_,_,_,t,l⟩ := dir_use u
  exact (p _ l).trans t.symm

lemma InBall.lift (p : InBall z a f)
    (b : ∀ t, m.keep t → z i - a ≤ t ∧ t ≤ z i + a) :
    InBall z a (Forms.lift W i m f) := by
  intro x h j
  obtain ⟨_,u,t,_,l⟩ := lift_use h
  by_cases e : j = i
  · subst j;exact b _ u
  · have v := p _ l j
    rwa [update_of_ne e] at v


end Gibbs.Forms
