import JointAreaLaws.Clock.Comparison

/-! Readout of idle cells. Private memory on an idle edge is unchanged,
and the data at a vertex remain in place when its incident edges are
idle. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Finset Equiv Tree Lower Real
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

omit [Fintype R] in
theorem fact_fixed {y : World R m n} {x : Memory R m n} (f : Joint R m n) {e} (h : y e = idle m) :
    (factor y f x).2 e = x.2 e := by
  by_cases he : e = f
  · subst f;rw [factor_off h];rfl
  unfold factor
  split
  · rw [lift_apply]
    exact Function.update_of_ne he _ _
  rfl

theorem gauge_work {y : World R m n} {e : Joint R m n} (h : y e = idle m) (x) :
    (gauge y x).2 e = x.2 e := by
  have ht (S : Finset (Joint R m n)) :
      (S.noncommProd (factor y) (pairwise y S) x).2 e = x.2 e := by
    induction S using Finset.induction_on with
    | empty => rw [noncommProd_empty];rfl
    | insert f S hf ih =>
      rw [noncommProd_insert_of_notMem _ _ _ _ hf,Perm.mul_apply,fact_fixed f h]
      exact ih
  exact ht _

theorem gauge_record {y : World R m n} {v : Slot R m n}
    (h : ∀ e,incident e v → y e = idle m) (x) : (gauge y x).1 v = x.1 v := by
  have hs (e z) : (factor y e z).1 v = z.1 v := by
    by_cases he : incident e v
    · rw [factor_off (h _ he)];rfl
    unfold factor
    split
    · rw [lift_apply,put_away he]
    rfl
  have ht (S : Finset (Joint R m n)) :
      (S.noncommProd (factor y) (pairwise y S) x).1 v = x.1 v := by
    induction S using Finset.induction_on with
    | empty => rw [noncommProd_empty];rfl
    | insert f S hf ih =>
      rw [noncommProd_insert_of_notMem _ _ _ _ hf,Perm.mul_apply,hs]
      exact ih
  exact ht _

def busy (e : Joint R m n) (z : Raw R m n) := z.1 e ≠ idle m
instance (e : Joint R m n) (z) : Decidable (busy e z) := by unfold busy;infer_instance

def cold (e : Joint R m n) (z : Raw R m n) := z.1 e = idle m ∧ z.2.2 e = clean m
instance (e : Joint R m n) (z) : Decidable (cold e z) := by unfold cold;infer_instance

theorem cold_iff (e : Joint R m n) (z : Raw R m n) : cold e (encode R m n z) ↔ cold e z := by
  unfold cold
  change z.1 e = _ ∧ (gauge z.1 z.2).2 e = _ ↔ _
  exact and_congr_right fun he => by rw [gauge_work he]

theorem cold_failure (z : Raw R m n) (e : Joint R m n) :
    ¬cold e z → busy e z ∨ bad e (encode R m n z) := by
  rw [← cold_iff]
  exact fun h => or_iff_not_imp_left.mpr fun hb => idle_bad _ (not_not.mp hb)
    (fun hw => h ⟨not_not.mp hb,hw⟩)

def distanceCost (e : Joint R m n) (v : Raw R m n → ℂ) :=
  ∑ z, if cold e z then 0 else ‖v z‖^2

theorem distance_bound (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ) :
    distanceCost e v ≤ 3*Clock.expense m*paid hq e v + 2*leakage m q*Lower.mass v := by
  have h := hot_mass hq e v
  rw [sum_filter] at h
  apply le_trans _ ((add_le_add h (penalty_le hq e v)).trans ?_)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have ht := cold_failure z e
    unfold busy at ht
    split_ifs <;> first | positivity | linarith [sq_nonneg ‖v z‖] | tauto
  linarith [le_mul_of_one_le_left (paid_nn hq e v) (expense_one m)]

end JointAreaLaws.Clock
