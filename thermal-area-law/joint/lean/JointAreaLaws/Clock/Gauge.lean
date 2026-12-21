import JointAreaLaws.Clock.Programs

/-! Simultaneous decoding is a permutation on the entire basis. A free
clock can be varied while every other factor of the permutation stays
fixed, even for syntactically defective remote words. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Equiv Tree
set_option synthInstance.maxSize 512

variable {R : Type} {m n : ℕ} [DecidableEq R]

open Classical in
def factor (y : World R m n) (e : Joint R m n) : Perm (Memory R m n) :=
  if h : ∃ s,active y e s then lift e (program e.2 h.choose) else 1

theorem factor_on {y : World R m n} {e s} (h : active y e s) :
    factor y e = lift e (program e.2 s) := by
  have he : ∃ t,active y e t := ⟨s,h⟩
  rw [factor,dif_pos he,show he.choose = s from show_inj (he.choose_spec.1.symm.trans h.1)]

theorem factor_off {y : World R m n} {e} (h : y e = idle m) : factor y e = 1 :=
  dif_neg fun ⟨s,hs⟩ => show_ne s (hs.1.symm.trans h)

theorem factor_other {y : World R m n} {e f} (h : free y e) (hf : f ≠ e) (c) :
    factor (Function.update y e c) f = factor y f := by
  by_cases he : ∃ s,active y f s
  · obtain ⟨s,hs⟩ := he
    rw [factor_on ((active_stable h hf c s).mpr hs),factor_on hs]
  rw [factor,dif_neg (fun ⟨s,hs⟩ => he ⟨s,(active_stable h hf c s).mp hs⟩),factor,dif_neg he]

theorem pairwise (y : World R m n) (s : Finset (Joint R m n)) :
    (s : Set _).Pairwise (Function.onFun Commute (factor y)) := by
  intro e _ f _ h
  change Commute (factor y e) (factor y f)
  unfold factor
  split
  · rename_i he
    split
    · rename_i hf
      exact lift_comm (exclusive he.choose_spec.2 (Ne.symm h) hf.choose_spec.1) _ _
    exact Commute.one_right _
  exact Commute.one_left _

theorem factor_free {y : World R m n} {e f} (h : free y e) (hf : f ≠ e) (p : Perm (Pair m)) :
    Commute (lift e p) (factor y f) := by
  unfold factor
  split
  · rename_i hh
    exact lift_comm (exclusive h hf hh.choose_spec.1) _ _
  exact Commute.one_right _

variable [Fintype R]

def gauge (y : World R m n) := univ.noncommProd (factor y) (pairwise y _)
def clear (y : World R m n) (e : Joint R m n) := Function.update y e (idle m)
def localTime (y : World R m n) (e : Joint R m n) (s : Stage m) :=
  Function.update y e (showStage s)

omit [Fintype R] in
@[simp] theorem clear_here (y : World R m n) (e) : clear y e e = idle m := Function.update_self _ _ _
omit [Fintype R] in
@[simp] theorem time_here (y : World R m n) (e s) : localTime y e s e = showStage s :=
  Function.update_self _ _ _

theorem split_gauge (y : World R m n) (e) :
    gauge y = factor y e * (univ.erase e).noncommProd (factor y) (pairwise y _) :=
  (univ.mul_noncommProd_erase (mem_univ e) _ _).symm

theorem erase_same {y : World R m n} {e} (h : free y e) (c) :
    (univ.erase e).noncommProd (factor (Function.update y e c)) (pairwise _ _) =
    (univ.erase e).noncommProd (factor y) (pairwise _ _) :=
  noncommProd_congr rfl (fun _ hj => factor_other h (mem_erase.mp hj).1 _) _

theorem clear_gauge {y : World R m n} {e} (h : free y e) :
    gauge (clear y e) = (univ.erase e).noncommProd (factor y) (pairwise _ _) := by
  rw [split_gauge _ e,factor_off (clear_here _ _),one_mul,clear,erase_same h]

theorem time_gauge {y : World R m n} {e} (h : free y e) (s : Stage m) :
    gauge (localTime y e s) = lift e (program e.2 s) * gauge (clear y e) := by
  have ht : active (localTime y e s) e s := ⟨time_here _ _ _,(free_update _ _ _).mpr h⟩
  rw [split_gauge _ e,factor_on ht,clear_gauge h,localTime,erase_same h]

theorem fetch_clear {y : World R m n} {e} (h : free y e) (x) :
    fetch e (gauge (clear y e) x) = fetch e x := by
  have he (s : Finset (Joint R m n)) (hs : e ∉ s) :
      fetch e (s.noncommProd (factor y) (pairwise _ _) x) = fetch e x := by
    induction s using Finset.induction_on with
    | empty => rw [noncommProd_empty];rfl
    | insert j s hj ih =>
      rw [mem_insert,not_or] at hs
      rw [noncommProd_insert_of_notMem _ _ _ _ hj,Perm.mul_apply]
      unfold factor at *
      split
      · rename_i hx
        rw [lift_apply,fetch_local (exclusive h (Ne.symm hs.1) hx.choose_spec.1)]
        exact ih hs.2
      exact ih hs.2
  rw [clear_gauge h];exact he _ (notMem_erase _ _)

theorem commute_clear {y : World R m n} {e} (h : free y e) (p : Perm (Pair m)) :
    Commute (lift e p) (gauge (clear y e)) := by
  have he (s : Finset (Joint R m n)) (hs : e ∉ s) :
      Commute (lift e p) (s.noncommProd (factor y) (pairwise _ _)) := by
    induction s using Finset.induction_on with
    | empty => rw [noncommProd_empty];exact Commute.one_right _
    | insert j s hj ih =>
      rw [mem_insert,not_or] at hs
      rw [noncommProd_insert_of_notMem _ _ _ _ hj]
      exact (factor_free h (Ne.symm hs.1) p).mul_right (ih hs.2)
  rw [clear_gauge h];exact he _ (notMem_erase _ _)

theorem fetch_time {y : World R m n} {e} (h : free y e) (s : Stage m) (x) :
    fetch e (gauge (localTime y e s) x) = program e.2 s (fetch e x) := by
  rw [time_gauge h,Perm.mul_apply,fetch_lift,fetch_clear h]

theorem swap_time {y : World R m n} {e} (h : free y e) (x) :
    gauge (localTime y e (endStage m .carry)) x =
      gauge (localTime y e (endStage m .rest)) (swapAt e x.1,x.2) := by
  rw [time_gauge h,time_gauge h,program_swap,program_rest,lift_one,one_mul,
    (commute_clear h _).eq,Perm.mul_apply,lift_flip]

def encode (R : Type) (m n : ℕ) [Fintype R] [DecidableEq R] : Perm (Raw R m n) where
  toFun z := (z.1,gauge z.1 z.2)
  invFun z := (z.1,(gauge z.1).symm z.2)
  left_inv _ := by simp
  right_inv _ := by simp

end JointAreaLaws.Clock
