import Gibbs.Forms.Boundary

/-! # A single reduction only uses one coordinate line -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

lemma at_point (a : i ∈ I) (e : diff W I f = 0) (m : Rule) (x : Site d) :
    sweep W I i m f x = f x +
      ((W i).diff (m.lift (W i) (row i f x)) (x i) +
        m.lift (W i) ((W i).diff (row i f x)) (x i)) := by
  rw [sweep_eq a e,Pi.add_apply,Pi.add_apply,dir,row_lift,lift,row_dir]

lemma used (a : i ∈ I) (e : diff W I f = 0) (p : sweep W I i m f x ≠ 0) :
    ∃ t, f (update x i t) ≠ 0 := by
  by_contra! l
  have z : row i f x = 0 := funext l
  have v : f x = 0 := by simpa using l (x i)
  have u : (W i).diff 0 = 0 := by funext;simp [Line.diff]
  exact p (by rw [at_point a e,v,z,m.lift_zero,u,m.lift_zero];simp)

lemma odd_removed (a : i ∈ I) (p : Typed W I (r+1) f) (e : diff W I f = 0)
    (o : Based (W i) t) (h : sweep W I i (Rule.full t) f x ≠ 0) : x i % 2 = 0 := by
  have u := (p.add (p.lift a (Rule.full t)).diff) x h
  by_contra n
  have l := (u.1 i).odd (by omega)
  have g : ¬((W i).free (x i) ∧ (Rule.full t).keep (x i)) :=
    fun w => n w.1.1.1
  apply h
  rw [at_point a e,full_diff o l,Rule.lift,if_neg g,add_zero,row,update_eq_self,cancel]

lemma even_removed (a : i ∈ I) (p : Typed W I (r+1) f) (e : diff W I f = 0)
    (o : (W i).vertex m.base) (u : ∀ y, f y ≠ 0 → m.keep (y i))
    (v : ¬m.keep m.base) (h : sweep W I i m f x ≠ 0) : x i % 2 = 1 := by
  by_contra n
  have w : x i % 2 = 0 := by omega
  have z : row i f x m.base = 0 :=
    Classical.byContradiction fun t => v (by simpa only [update_self] using u _ t)
  have b : row i f x (x i) = f x := by rw [row,update_eq_self]
  have q : row i f x (x i) ≠ 0 → (W i).active (x i) ∧ m.keep (x i) := by
    rw [b]
    exact fun j => ⟨(p x j).1 i,u x j⟩
  apply h
  rw [at_point a e,diff_even w,zero_add,local_diff m o z w q,b,cancel]


end Gibbs.Forms
