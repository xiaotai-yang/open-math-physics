import JointAreaLaws.Clock.Rates

/-! The complete hard comparison, uniformly in the number of copies
and in the logical data word. -/
noncomputable section
namespace JointAreaLaws.Clock
open Matrix Gibbs Real Finset Equiv Lower Tree
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {R : Type} [Fintype R] [DecidableEq R] {m n : ℕ} {q : ℝ}

def task (e : Joint R m n) (v : Raw R m n → ℂ) (z : Raw R m n) :=
  (if openEdge (alphabet m) e z.2.1 then gateCost e v z else 0) +
  (if equalAt e z.2.1 then ‖v z‖^2 else 0)

def jobs (v : Raw R m n → ℂ) := ∑ e : Joint R m n,capacityEdge e.2 * ∑ z, task e v z

def combo (hq : |q| ≤ 1) (R : Type) [Fintype R] [DecidableEq R] (m n : ℕ) :=
  ∑ e : Joint R m n, (rate e.2:ℂ) • hard e q hq

def cost (hq : |q| ≤ 1) (v : Raw R m n → ℂ) :=
  ∑ e : Joint R m n,rate e.2*paid hq e v

def readTest (e : Joint R m n) : Probe R m n :=
  ⟨e,equalAt e,0,by simp⟩

def moveTest (e : Joint R m n) : Probe R m n :=
  ⟨e,openEdge (alphabet m) e,(drag e.2:ℂ),by
    rw [Complex.norm_real,drag,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact sqrt_le_one.mpr (ratio_le _)⟩

variable (hq : |q| ≤ 1) (e : Joint R m n) (v : Raw R m n → ℂ)

omit [Fintype R] in
theorem read_apply (z) : ‖(readTest e).apply v z‖^2 =
    if equalAt e z.2.1 then ‖v z‖^2 else 0 := by
  by_cases h : equalAt e z.2.1 <;> simp [readTest,Probe.apply,h]

omit [Fintype R] in
theorem move_apply (z) : ‖(moveTest e).apply v z‖^2 =
    if openEdge (alphabet m) e z.2.1 then gateCost e v z else 0 := by
  by_cases h : openEdge (alphabet m) e z.2.1 <;> simp [moveTest,Probe.apply,h,gateCost]

omit [Fintype R] in
theorem task_nn (z) : 0 ≤ task e v z := by
  rw [task,← move_apply,← read_apply];positivity

theorem jobs_nn : 0 ≤ jobs v := sum_nonneg fun _ _ =>
  mul_nonneg (capacity_pos _).le (sum_nonneg fun _ _ => task_nn _ _ _)

include hq

theorem cost_pos : 0 ≤ cost hq v :=
  sum_nonneg fun _ _ => mul_nonneg (rate_pos _).le (paid_nn _ _ _)

theorem combo_eq : form (combo hq R m n) (v ∘ (encode R m n).symm) = cost hq v := by
  simp only [combo,form_sum,form_scale,cost,paid]

theorem read_base :
    q^2*(∑ z ∈ bases e,‖(readTest e).apply v z‖^2) ≤ 9*length m^2*paid hq e v := by
  simp only [read_apply,← sum_filter]
  exact (reject_pay hq e v).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (length m)]) (paid_nn _ _ _))

theorem move_base :
    q^2*(∑ z ∈ bases e,‖(moveTest e).apply v z‖^2) ≤ 9*length m^2*paid hq e v := by
  simp only [move_apply,← sum_filter];exact scan_pay _ _ _

theorem task_paid (hℓ : leakage m q ≤ 1) :
    q^2*∑ z, task e v z ≤ 140000 * Clock.expense m * ∑ f ∈ near e,paid hq f v := by
  have h₁ := (readTest e).compare v hq hℓ (read_base hq e v)
  have h₂ := (moveTest e).compare v hq hℓ (move_base hq e v)
  have ht : ∑ z,task e v z = Lower.mass ((moveTest e).apply v) + Lower.mass ((readTest e).apply v) := by
    simp only [Lower.mass,move_apply,read_apply,task,sum_add_distrib]
  change _ ≤ 70000*Clock.expense m*∑ f ∈ near e,paid hq f v at h₁ h₂
  rw [ht]
  linarith

theorem hard_comparison (hℓ : leakage m q ≤ 1) :
    q^2 * jobs v ≤ 1680000 * Clock.expense m * cost hq v := by
  have ht := congestion (fun e => paid hq e v) (fun _ => paid_nn _ _ _)
  rw [jobs,mul_sum]
  calc
    _ ≤ ∑ e : Joint R m n, 140000 * Clock.expense m *
        (capacityEdge e.2 * ∑ f ∈ near e,paid hq f v) := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm _ (capacityEdge _),mul_left_comm (140000 * Clock.expense m)]
      exact mul_le_mul_of_nonneg_left (task_paid hq i v hℓ) (capacity_pos _).le
    _ ≤ _ := by
      rw [← mul_sum,cost]
      have hh : 0 ≤ Clock.expense m := zero_le_one.trans (expense_one _)
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 140000*Clock.expense m)).trans_eq
        (by ring)

end JointAreaLaws.Clock
