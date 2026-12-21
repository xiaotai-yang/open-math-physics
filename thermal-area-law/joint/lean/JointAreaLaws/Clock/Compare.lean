import JointAreaLaws.Clock.Locks

/-! Reversible comparison along one pair of rows. Two bits per cell
store the incoming and outgoing flags. Every comparison takes the same
number of steps, including comparisons that fail at the first digit. -/
noncomputable section
namespace JointAreaLaws.Clock
open Finset Equiv

abbrev Work (m : ℕ) := Pos m → Bool × Bool
def clean (m : ℕ) : Work m := fun _ => (false,false)

variable {m : ℕ}

def check (i : Pos m) (bit : Bool) (w : Work m) :=
  Function.update w i ((w i).1, (w i).2 ^^ ((w i).1 || bit))

theorem check_twice (i : Pos m) (b) : Function.Involutive (check i b) := by
  intro w
  simp only [check,Function.update_self,Function.update_idem]
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Prod.mk.eta,Function.update_eq_self]

def copy (j : Fin m) (w : Work m) :=
  Function.update w j.succ ((w j.succ).1 ^^ (w j.castSucc).2,(w j.succ).2)

theorem succ_ne (j : Fin m) : j.succ ≠ j.castSucc := by simp [Fin.ext_iff]

theorem copy_twice (j : Fin m) : Function.Involutive (copy j) := by
  intro w
  simp only [copy,Function.update_self,Function.update_idem,
    Function.update_of_ne (Ne.symm (succ_ne j))]
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Prod.mk.eta,Function.update_eq_self]

def prior (b : Pos m → Bool) (i : Pos m) : Perm (Work m) :=
  Fin.induction 1 (fun j p =>
    (copy_twice j).toPerm _ * (check_twice j.castSucc (b j.castSucc)).toPerm _ * p) i

def after (b : Pos m → Bool) (i : Pos m) : Perm (Work m) :=
  (check_twice i (b i)).toPerm _ * prior b i

@[simp] theorem prior_first (b : Pos m → Bool) (w : Work m) : prior b 0 w = w := rfl

theorem after_gate (b : Pos m → Bool) (i : Pos m) (w : Work m) :
    after b i w = check i (b i) (prior b i w) := rfl

theorem prior_next (b : Pos m → Bool) (j : Fin m) (w : Work m) :
    prior b j.succ w = copy j (after b j.castSucc w) := by
  rw [prior,Fin.induction_succ]
  rfl

theorem prior_clean (b : Pos m → Bool) (i : Pos m) (w : Work m) (k : Pos m) (h : i < k) :
    prior b i w k = w k := by
  induction i using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have he : j.castSucc < k := lt_trans Fin.castSucc_lt_succ h
    rw [prior_next,copy,Function.update_of_ne h.ne',after_gate,check,Function.update_of_ne he.ne',ih he]

theorem after_clean (b : Pos m → Bool) (i : Pos m) (w : Work m) (k : Pos m) (h : i < k) :
    after b i w k = w k := by rw [after_gate,check,Function.update_of_ne h.ne',prior_clean _ _ _ _ h]

theorem output_free (b : Pos m → Bool) (i : Pos m) (w : Work m) :
    (prior b i w i).2 = (w i).2 := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    rw [prior_next,copy,Function.update_self]
    rw [after_clean b j.castSucc w j.succ Fin.castSucc_lt_succ]

theorem output_eq (b : Pos m → Bool) (i : Pos m) :
    (after b i (clean m) i).2 = false ↔ ∀ j ≤ i,b j = false := by
  induction i using Fin.induction with
  | zero =>
    have he (j : Pos m) : j ≤ 0 ↔ j = 0 := by simp
    simp [after_gate,check,clean,he]
  | succ k ih =>
    have hp : (prior b k.succ (clean m) k.succ).1 = (after b k.castSucc (clean m) k.castSucc).2 := by
      rw [prior_next,copy,Function.update_self,after_clean _ _ _ _ (show k.castSucc < k.succ from Fin.castSucc_lt_succ)]
      simp [clean]
    have ht : (after b k.succ (clean m) k.succ).2 =
        ((after b k.castSucc (clean m) k.castSucc).2 || b k.succ) := by
      rw [after_gate,check,Function.update_self,hp,output_free]
      simp [clean]
    rw [ht,Bool.or_eq_false_iff,ih]
    constructor
    · rintro ⟨h,h'⟩ j hj
      by_cases he : j = k.succ
      · rwa [he]
      exact h j (by simp only [Fin.le_def,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ] at *;omega)
    exact fun h => ⟨fun j hj => h j (hj.trans (show k.castSucc < k.succ from Fin.castSucc_lt_succ).le),h _ le_rfl⟩

theorem compare_all (b : Pos m → Bool) :
    (after b (Fin.last m) (clean m) (Fin.last m)).2 = false ↔ ∀ j,b j = false := by
  rw [output_eq]
  exact ⟨fun h j => h j (Fin.le_last _),fun h j _ => h j⟩

end JointAreaLaws.Clock
