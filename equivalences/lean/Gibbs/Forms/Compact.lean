import Gibbs.Forms.Exact

/-! # A compactly supported primitive in degree below the top dimension -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

theorem compact (q : Long W I z (a + I.card)) (v : r+1 < I.card)
    (p : Typed W I (r+1) f) (e : diff W I f = 0) (w : InBall z a f) :
    ∃ g, Typed W I r g ∧ InBall z (a + I.card) g ∧ diff W I g = f := by
  have plan : Plan W I r 1 (fun j => InBall z (a+j)) := by
    refine ⟨fun _ i => absurd rfl i,?_⟩
    intro n l i s h u j o
    obtain ⟨b,t,k⟩ := q i s
    let m : Rule := ⟨b,fun y => z i - (a+n : ℕ) ≤ y ∧ y ≤ z i + (a+n : ℕ)⟩
    have g : InBall z (a+n) (lift W i m h) := o.lift (fun _ r => r)
    rw [← Nat.add_assoc]
    refine ⟨m,o.next.add g.deriv,fun _ c => (c.add g).next,?_⟩
    have y : ¬m.keep b := by dsimp [m];omega
    exact fun _ d => even_removed s u j t (fun _ x => o _ x i) y d
  apply plan.solve p e w
  intro x h u
  have b : I.filter (fun i => x i % 2 = 1) = I := filter_true_of_mem u
  rw [degree,b] at h
  omega


end Gibbs.Forms
