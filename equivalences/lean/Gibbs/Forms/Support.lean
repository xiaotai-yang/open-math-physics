import Gibbs.Forms.Coordinate

/-! # The differential raises the degree, the primitive lowers it -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

lemma lift_use (h : lift W i m f x ≠ 0) :
    (W i).free (x i) ∧ m.keep (x i) ∧
      ∃ t, (W i).edge t ∧ f (update x i t) ≠ 0 := by
  have a : (W i).free (x i) ∧ m.keep (x i) :=
    Classical.byContradiction fun q => h (if_neg q)
  refine ⟨a.1,a.2,?_⟩
  by_contra! t
  have j : ∀ t, (W i).edge t → row i f x t = (0 : ℤ → 𝔹) t := t
  exact h (by rw [lift,m.lift_congr j,m.lift_zero];rfl)

lemma Typed.dir (p : Typed W I r f) (a : i ∈ I) :
    Typed W I (r+1) (Forms.dir W i f) := by
  intro x h
  obtain ⟨u,t,v,_,o⟩ := dir_use h
  obtain ⟨q,l⟩ := p _ o
  refine ⟨from_update q (Or.inr u),?_⟩
  rw [degree_update a,if_neg (by have := v.1;omega)] at l
  rw [degree_at a,if_pos u.1]
  omega

lemma Typed.diff (p : Typed W I r f) : Typed W I (r+1) (Forms.diff W I f) := by
  intro x h
  obtain ⟨i,u,m⟩ := diff_use h
  exact p.dir u _ m

lemma Typed.lift (p : Typed W I (r+1) f) (a : i ∈ I) (m : Rule) :
    Typed W I r (Forms.lift W i m f) := by
  intro x h
  obtain ⟨u,_,t,v,o⟩ := lift_use h
  obtain ⟨q,l⟩ := p _ o
  refine ⟨from_update q (Or.inl u),?_⟩
  rw [degree_update a,if_pos v.1] at l
  rw [degree_at a,if_neg (by have := u.1.1;omega)]
  omega

lemma diff_local (h : ∀ y, Near 1 x y → f y = g y) :
    diff W I f x = diff W I g x := by
  have e : diff W I (f+g) x = 0 := by
    by_contra a
    obtain ⟨_,_,v⟩ := diff_use a
    obtain ⟨_,_,_,j,k⟩ := dir_use v
    exact k (by rw [Pi.add_apply,h _ j,cancel])
  rw [diff_add,Pi.add_apply] at e
  exact add_right_cancel (e.trans (cancel _).symm)


end Gibbs.Forms
