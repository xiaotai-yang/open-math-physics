import Gibbs.Forms.Commute

/-! # The boundary of a boundary and the homotopy identity -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}
variable {W V : Box d} {I J : Finset (Fin d)} {i j : Fin d}
  {f g h : Field d} {x y z : Site d} {m : Rule} {r k a : ℕ} {t : ℤ}

@[simp] lemma add_self (f : Field d) : f + f = 0 := by funext;simp

lemma diff_empty (W : Box d) (f : Field d) : diff W ∅ f = 0 := sum_empty
lemma diff_insert (a : i ∉ I) (W : Box d) (f : Field d) :
    diff W (insert i I) f = dir W i f + diff W I f := sum_insert a

lemma diff_split (a : i ∈ I) (W : Box d) (f : Field d) :
    diff W I f = dir W i f + diff W (I.erase i) f := (add_sum_erase _ _ a).symm

lemma commute_sum (a : i ∉ I) (W : Box d) (f : Field d) :
    dir W i (diff W I f) = diff W I (dir W i f) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [diff_empty,diff_empty]
    funext x
    simp [dir,Line.diff,row]
  | @insert j J v ih =>
    obtain ⟨l,t⟩ := not_or.mp (mt mem_insert.mpr a)
    rw [diff_insert v,diff_insert v,dir_add,commute_dir (Ne.symm l),ih t]

theorem square (W : Box d) (I : Finset (Fin d)) (f : Field d) :
    diff W I (diff W I f) = 0 := by
  induction I using Finset.induction_on with
  | empty => rw [diff_empty]
  | @insert i J v ih =>
    rw [diff_insert v,diff_insert v,dir_add,diff_add,dir_dir,commute_sum v,ih,
      zero_add,add_zero,add_self]

lemma lift_sum (a : i ∉ I) (W : Box d) (m : Rule) (f : Field d) :
    lift W i m (diff W I f) = diff W I (lift W i m f) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [diff_empty,diff_empty]
    funext x
    exact congrFun (m.lift_zero _) _
  | @insert j J v ih =>
    obtain ⟨l,t⟩ := not_or.mp (mt mem_insert.mpr a)
    rw [diff_insert v,diff_insert v,lift_add,commute_lift l,ih t]

def sweep (W : Box d) (I : Finset (Fin d)) (i : Fin d) (m : Rule) (f : Field d) :=
  f + diff W I (lift W i m f)

lemma sweep_eq (a : i ∈ I) (e : diff W I f = 0) (m : Rule) :
    sweep W I i m f = f + (dir W i (lift W i m f) + lift W i m (dir W i f)) := by
  rw [diff_split a] at e
  have l : dir W i f = diff W (I.erase i) f :=
    add_right_cancel (e.trans (add_self _).symm)
  rw [sweep,diff_split a,l,lift_sum (notMem_erase _ _)]


end Gibbs.Forms
