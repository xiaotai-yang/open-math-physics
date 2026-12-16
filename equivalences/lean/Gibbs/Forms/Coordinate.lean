import Gibbs.Forms.Fields

/-! # Coordinate sums and their locality -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

lemma row_row (x : Site d) (i : Fin d) (f : Field d) (t : ℤ) :
    row i f (update x i t) = row i f x := by
  funext a
  simp [row]

lemma row_dir (W : Box d) (i : Fin d) (f : Field d) (x : Site d) :
    row i (dir W i f) x = (W i).diff (row i f x) := by
  funext t
  rw [row,dir,row_row,update_self]

lemma row_lift (W : Box d) (i : Fin d) (m : Rule) (f : Field d) (x : Site d) :
    row i (lift W i m f) x = m.lift (W i) (row i f x) := by
  funext t
  rw [row,lift,row_row,update_self]

lemma row_add (i : Fin d) (f g : Field d) (x : Site d) :
    row i (f+g) x = row i f x + row i g x := rfl

lemma dir_add (W : Box d) (i : Fin d) (f g : Field d) :
    dir W i (f+g) = dir W i f + dir W i g := by
  funext x
  rw [Pi.add_apply,dir,row_add,diff_add]
  rfl

lemma lift_add (W : Box d) (i : Fin d) (m : Rule) (f g : Field d) :
    lift W i m (f+g) = lift W i m f + lift W i m g := by
  funext x
  rw [Pi.add_apply,lift,row_add,Rule.lift_add]
  rfl

lemma diff_add (W : Box d) (I : Finset (Fin d)) (f g : Field d) :
    diff W I (f+g) = diff W I f + diff W I g := by
  simp only [diff,dir_add,sum_add_distrib]

lemma dir_val (h : (W i).edge (x i)) (f : Field d) : dir W i f x =
    f (update x i (x i-1)) + f (update x i (x i+1)) := diff_at h

lemma dir_use (h : dir W i f x ≠ 0) :
    (W i).edge (x i) ∧ ∃ t, (W i).vertex t ∧
      Near 1 x (update x i t) ∧ f (update x i t) ≠ 0 := by
  have u : (W i).edge (x i) := Classical.byContradiction fun a => h (diff_off a)
  have n {b : ℤ} (p : x i - 1 ≤ b) (q : b ≤ x i + 1) : Near 1 x (update x i b) := by
    intro j
    by_cases e : j = i
    · subst j;rw [update_self];omega
    · rw [update_of_ne e];omega
  rw [dir_val u] at h
  refine ⟨u,?_⟩
  by_cases l : f (update x i (x i-1)) = 0
  · exact ⟨_,u.high,n (by omega) le_rfl,fun t => h (by rw [l,t,add_zero])⟩
  · exact ⟨_,u.low,n le_rfl (by omega),l⟩

lemma diff_use (h : diff W I f x ≠ 0) :
    ∃ i ∈ I, dir W i f x ≠ 0 := by
  rw [diff,sum_apply] at h
  exact exists_ne_zero_of_sum_ne_zero h


end Gibbs.Forms
