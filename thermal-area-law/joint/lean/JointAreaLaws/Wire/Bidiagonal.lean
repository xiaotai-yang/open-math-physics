import JointAreaLaws.Wire.Singular

/-!
We weaken the first row and the final column of the difference matrix.
This gives an end-to-end inverse entry equal to the length while keeping
all singular values at least the reciprocal of twice the length.
-/
noncomputable section
namespace JointAreaLaws.Wire
open Matrix Finset Real
variable {n : ℕ}

def stretch (a i : Fin (n+1)) : ℝ :=
  if i = a then √((n:ℝ)+1) else 1

theorem stretch_ge (a i : Fin (n+1)) : 1 ≤ stretch a i := by
  unfold stretch;split
  · exact one_le_sqrt.mpr (by simp)
  exact le_rfl

theorem stretch_ne (a i : Fin (n+1)) : stretch a i ≠ 0 := (zero_lt_one.trans_le (stretch_ge a i)).ne'

theorem stretch_sum (a : Fin (n+1)) :
    ∑ i,stretch a i ^ 2 ≤ 2*(n+1:ℝ) := by
  have he (i) : stretch a i ^ 2 = 1 + if i = a then (n:ℝ) else 0 := by
    unfold stretch;split
    · rw [sq_sqrt (by positivity),add_comm]
    · simp
  simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    sum_ite_eq',mem_univ,if_true]
  push_cast
  linarith

def link (n : ℕ) : Mat (Fin (n+1)) := Matrix.of fun i j =>
  ((if i = j then 1 else 0) - (if i.val = j.val+1 then 1 else 0)) /
    (stretch 0 i * stretch (Fin.last n) j)

def primitive (n : ℕ) : Mat (Fin (n+1)) := Matrix.of fun i j =>
  if j ≤ i then stretch (Fin.last n) i * stretch 0 j else 0

theorem link_le (i j : Fin (n+1)) : |link n i j| ≤ 1 := by
  have h := one_le_mul_of_one_le_of_one_le (stretch_ge 0 i) (stretch_ge (Fin.last n) j)
  rw [link,of_apply,abs_div,abs_of_pos (zero_lt_one.trans_le h),div_le_iff₀ (zero_lt_one.trans_le h),
    one_mul]
  split_ifs <;> simp <;> linarith

theorem link_zero (i j : Fin (n+1)) (h : i ≠ j) (k : i.val ≠ j.val+1) :
    link n i j = 0 := by simp [link,h,k]

theorem primitive_end (n : ℕ) :
    primitive n (Fin.last n) 0 = (n:ℝ)+1 := by
  simp only [primitive,of_apply,Fin.zero_le,if_true,stretch,mul_self_sqrt (by positivity : 0 ≤ (n:ℝ)+1)]

theorem cancel_entry (i j k : Fin (n+1)) :
    link n i j * primitive n j k =
    ((if j = i then 1 else 0) - (if j.val+1 = i.val then 1 else 0)) *
      (if k ≤ j then stretch 0 k / stretch 0 i else 0) := by
  rw [link,primitive,of_apply,of_apply]
  rw [if_congr (eq_comm (a := i) (b := j)) rfl rfl,
    if_congr (eq_comm (a := i.val) (b := j.val+1)) rfl rfl]
  split_ifs <;> field_simp [stretch_ne] <;> ring

theorem link_mul (n : ℕ) : link n * primitive n = 1 := by
  ext i k
  rw [Matrix.mul_apply,one_apply]
  simp only [cancel_entry,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true]
  cases i using Fin.cases with
  | zero =>
    have he (j : Fin (n+1)) : j.val+1 ≠ (0:Fin (n+1)).val := by simp
    simp only [if_neg (he _),sum_const_zero,sub_zero]
    by_cases hk : k = 0
    · subst k;simp [stretch_ne]
    rw [if_neg (show ¬ k ≤ 0 from fun h => hk (le_antisymm h (Fin.zero_le k))),if_neg (Ne.symm hk)]
  | succ i =>
    have he (j : Fin (n+1)) : j.val+1 = i.succ.val ↔ j = i.castSucc := by
      simp [Fin.ext_iff]
    simp only [he,sum_ite_eq',mem_univ,if_true]
    by_cases hk : i.succ = k
    · subst k;rw [if_pos le_rfl,if_neg (by simp [Fin.le_def]),if_pos rfl,sub_zero,
        div_self (stretch_ne _ _)]
    have hh : k ≤ i.succ ↔ k ≤ i.castSucc := by
      have hu : i.val+1 ≠ k.val := fun h => hk (Fin.ext h)
      simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega
    simp only [hh,sub_self,if_neg hk]

theorem primitive_mul (n : ℕ) : primitive n * link n = 1 := mul_eq_one_comm.mp (link_mul _)

theorem primitive_bound (n : ℕ) : squareSum (primitive n) ≤ (2*(n+1:ℝ))^2 := by
  calc
    _ ≤ ∑ i,∑ j,stretch (Fin.last n) i ^ 2 * stretch 0 j ^ 2 := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      simp only [primitive,of_apply]
      split
      · exact (mul_pow _ _ _).le
      norm_num;positivity
    _ ≤ _ := by
      simp only [← mul_sum,← sum_mul,sq (2*(n+1:ℝ))]
      exact mul_le_mul (stretch_sum _) (stretch_sum _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

def linkFrame (n : ℕ) : Singular (link n) (2*(n+1:ℝ)) :=
  Classical.choice (singular (primitive_mul n) (by positivity) (primitive_bound n))

end JointAreaLaws.Wire
