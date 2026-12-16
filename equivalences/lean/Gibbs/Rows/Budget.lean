import Gibbs.Rows.Accuracy

/-! # The cost of any word fits within a single exponential in the square of the size -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}
open Equilibrium
variable {η K L w p c : ℝ} {X : Region d} {U : Op (Bits Λ)}

def overhead := 4+8*norming⁻¹*expense
def costRate (t : ℝ) := overhead+4*t+10

lemma overhead_pos : 0 < overhead := by
  have p := norming_pos
  have h := expense_pos
  unfold overhead
  positivity

lemma costRate_pos (p : 0 ≤ t) : 0 < costRate t := by
  have h := overhead_pos
  unfold costRate
  positivity

lemma single_cost (q : 0 ≤ T) :
    2*single T ≤ overhead * exp (4*T+9) := by
  have p : T*exp (3*T+9) ≤ exp (4*T+9) := by
    rw [show 4*T+9 = T+(3*T+9) by ring,exp_add T (3*T+9)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp T]) (exp_nonneg _)
  have z : 1 ≤ exp (4*T+9) := one_le_exp_iff.mpr (by linarith)
  have d : 0 ≤ 8*norming⁻¹*expense := by
    have h := norming_pos
    have g := expense_pos
    positivity
  rw [single,moveCost,scalar,overhead]
  linarith [mul_le_mul_of_nonneg_left p d]

lemma single_rate (q : 0 ≤ t) (k : 1 ≤ x) :
    2*single (t*x) ≤ exp ((costRate t-1)*x) := by
  have d := zero_le_one.trans k
  apply (single_cost (mul_nonneg q d)).trans
  have u : overhead ≤ exp overhead := by linarith [add_one_le_exp overhead]
  apply (mul_le_mul_of_nonneg_right u (exp_nonneg _)).trans
  rw [←exp_add,costRate]
  exact exp_le_exp.mpr (by linarith [le_mul_of_one_le_right overhead_pos.le k])

lemma word_cost (q : 0 ≤ t) (k : 1 ≤ (n:ℝ)) :
    2*(2*single (t*n))^n ≤ Copy.budget (costRate t) n := by
  have h : 0 ≤ 2*single (t*n) := by
    linarith [single_ge (mul_nonneg q (Nat.cast_nonneg (α := ℝ) n))]
  have z : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine (mul_le_mul z (pow_le_pow_left₀ h (single_rate q k) n) (pow_nonneg h _) (exp_nonneg _)).trans ?_
  rw [←exp_nat_mul,←exp_add,Copy.budget]
  exact exp_le_exp.mpr (by nlinarith)

end Rows
end Gibbs
