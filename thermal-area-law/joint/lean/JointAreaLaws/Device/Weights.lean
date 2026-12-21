import JointAreaLaws.Clock.Ground

/-! A small local charge suffices for every slot whose incident clocks
are in use. Its total on the trial state is controlled by the sum of
the slot budgets, even though the core propagation rate is much larger. -/
noncomputable section
namespace JointAreaLaws.Device
open Tree Clock Finset Real Equiv Matrix Gibbs
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ}
def width (R : Type) [Fintype R] (m n : ℕ) := (Fintype.card R:ℝ)*(m+3:ℝ)*amount n

def touches (e : Joint R m n) (i : Slot R m n) (x : ℝ) := if incident e i then x else 0
def charge (e : Joint R m n) := ∑ i : Slot R m n, touches e i (budget i.2)
def noisy (i : Slot R m n) (y : World R m n) := ∃ e,incident e i ∧ y e ≠ idle m

instance (i : Slot R m n) (y) : Decidable (noisy i y) := Classical.propDecidable _
def damaged (i : Slot R m n) (z : Raw R m n) :=
  if noisy i z.1 then (1:ℝ) else 0

def disturbed (z : Raw R m n) := ∑ i,budget i.2 * damaged i z

def waste (z : Raw R m n) := ∑ e : Joint R m n, if cold e z then (0:ℝ) else 1

def overhead (z : Raw R m n) := ∑ e : Joint R m n, charge e * (if cold e z then (0:ℝ) else 1)

omit [Fintype R] [DecidableEq R] in
theorem damage_nn (i : Slot R m n) (z) : 0 ≤ damaged i z := by unfold damaged;split <;> norm_num
omit [DecidableEq R] in
theorem disturb_nn (z : Raw R m n) : 0 ≤ disturbed z :=
  sum_nonneg fun _ _ => mul_nonneg (budget_pos _).le (damage_nn _ _)

theorem charge_formula (e : Joint R m n) :
    charge e = budget (up e).2 + budget (down e).2 := by
  have h (i) : touches e i (budget i.2) =
      (if up e = i then budget i.2 else 0) + if down e = i then budget i.2 else 0 := by
    unfold touches incident
    by_cases he : up e = i
    · subst i;simp [Ne.symm (distinct e)]
    simp [he]
  simp only [charge,h,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

theorem charge_ge (hn : 2^m ≤ n+1) (e : Joint R m n) : 1 ≤ charge e := by
  rw [charge_formula]
  exact (budget_one hn _).trans (le_add_of_nonneg_right (budget_pos _).le)

theorem charge_pos (e : Joint R m n) : 0 ≤ charge e := by
  rw [charge_formula];exact add_nonneg (budget_pos _).le (budget_pos _).le

theorem charge_le (e : Joint R m n) : charge e ≤ 2*Clock.rate e.2 := by
  rw [charge_formula,two_mul]
  exact add_le_add (budget_le_level _) ((budget_le_level _).trans (dst_rate _))

theorem width_sum (R : Type) [Fintype R] (m n : ℕ) :
    ∑ i : Slot R m n,budget i.2 = width R m n := by
  rw [Fintype.sum_prod_type]
  simp only [vertex_total,sum_const,card_univ,nsmul_eq_mul,width,mul_assoc]

theorem charge_total (R : Type) [Fintype R] [DecidableEq R] (m n : ℕ) :
    ∑ e : Joint R m n, charge e ≤ 3*width R m n := by
  unfold charge touches
  rw [sum_comm,← width_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast at_le i) (budget_pos _).le

theorem waste_le (hn : 2^m ≤ n+1) (z : Raw R m n) : waste z ≤ overhead z := by
  refine sum_le_sum fun i _ => ?_
  split
  · simp
  rw [mul_one];exact charge_ge hn _

theorem disturb_le (z : Raw R m n) : disturbed z ≤ overhead z := by
  simp only [overhead,charge,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have he (e : Joint R m n) : 0 ≤ touches e i (budget i.2) *
      (if cold e z then (0:ℝ) else 1) := by
    unfold touches
    split_ifs <;> simp [(budget_pos i.2).le]
  rw [damaged];split
  · rename_i h
    obtain ⟨e,hi,hb⟩ := h
    have hc : ¬cold e z := fun h => hb h.1
    apply le_trans _ (single_le_sum (fun e _ => he e) (mem_univ e))
    rw [touches,if_pos hi,if_neg hc]
  rw [mul_zero];exact sum_nonneg fun e _ => he e

theorem overhead_paid {q : ℝ} (hq : |q| ≤ 1) (v : Raw R m n → ℂ) :
    (∑ z,overhead z * ‖v z‖^2) ≤ 6*Clock.expense m*Clock.cost hq v +
      6*leakage m q * width R m n * Lower.mass v := by
  have he : ∑ z,overhead z * ‖v z‖^2 = ∑ e, charge e * distanceCost e v := by
    unfold overhead distanceCost
    simp only [sum_mul,mul_assoc,ite_mul,one_mul,zero_mul,mul_sum]
    rw [sum_comm]
  rw [he]
  have h (e) : charge e*distanceCost e v ≤ 6*Clock.expense m*(Clock.rate e.2*paid hq e v) +
      2*leakage m q * Lower.mass v * charge e := by
    have ht := mul_le_mul_of_nonneg_left (distance_bound hq e v) (charge_pos e)
    have hd := mul_le_mul_of_nonneg_right (charge_le e)
      (mul_nonneg (zero_le_one.trans (Clock.expense_one m)) (paid_nn hq e v))
    linarith
  apply (sum_le_sum fun e _ => h e).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,Clock.cost]
  apply add_le_add le_rfl
  have ht : 0 ≤ leakage m q := by unfold leakage;positivity
  linarith [mul_le_mul_of_nonneg_left (charge_total R m n)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht) (Lower.mass_nn v))]

end JointAreaLaws.Device
