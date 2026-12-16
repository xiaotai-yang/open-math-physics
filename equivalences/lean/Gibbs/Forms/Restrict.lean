import Gibbs.Forms.Compact

/-! # Compatibility with clipping to rectangular boxes -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

structure Sub (V W : Box d) : Prop where
  low : ∀ i, (W i).lo ≤ (V i).lo
  high : ∀ i, (V i).hi ≤ (W i).hi
  ban : ∀ i, (V i).ban = (W i).ban

lemma Sub.active (b : Sub V W) (q : Active V x) : Active W x := by
  intro i
  rcases q i with ⟨⟨l,u,v⟩,j⟩|⟨l,u,v⟩
  · exact Or.inl ⟨⟨l,(b.low _).trans u,v.trans (b.high _)⟩,by rwa [← b.ban]⟩
  · exact Or.inr ⟨l,(b.low _).trans_lt u,v.trans_le (b.high _)⟩

lemma Typed.enlarge (p : Typed V I r f) (b : Sub V W) : Typed W I r f :=
  fun _ h => ⟨b.active (p _ h).1,(p _ h).2⟩

lemma Sub.previous (b : Sub V W) (a : Active V x) (t : ℤ) (u : (V i).vertex t)
    (g : Active W (update x i t)) : Active V (update x i t) := by
  have h := g i
  rw [update_self] at h
  exact a.update (Or.inl ⟨u,by rw [b.ban];exact (h.even u.1).2⟩)

lemma Sub.compare (b : Sub V W) (a : Active V x)
    (u : ∀ y, g y ≠ 0 → Active W y)
    (v : ∀ y, f y ≠ 0 → Active V y)
    (j : ∀ y, Active V y → f y = g y) :
    diff V I f x = diff W I g x := by
  rw [diff,diff,sum_apply,sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have q (t) (w : (V i).vertex t) : f (update x i t) = g (update x i t) := by
    by_cases d : Active V (update x i t)
    · exact j _ d
    have o : f (update x i t) = 0 := Classical.byContradiction fun h => d (v _ h)
    exact o.trans (Classical.byContradiction fun n => d (b.previous a t w (u _ n)) :
      g (update x i t) = 0).symm
  rcases Int.emod_two_eq_zero_or_one (x i) with l|l
  · rw [dir,dir,diff_even l,diff_even l]
  · have w := (a i).odd l
    rw [dir_val w,dir_val (((b.active a) i).odd l),q _ w.low,q _ w.high]

lemma Typed.consistent (b : Sub V W) (p : Typed V I r f) (a : Active V x) :
    Forms.diff V I f x = Forms.diff W I f x :=
  b.compare a (fun _ h => ((p.enlarge b) _ h).1) (fun _ h => (p _ h).1) (fun _ _ => rfl)


end Gibbs.Forms
