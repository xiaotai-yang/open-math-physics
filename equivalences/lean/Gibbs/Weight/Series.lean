import Gibbs.Weight.Product

/-! # Summable polynomial weights via an elementary telescope -/
noncomputable section
open Real Finset
namespace Gibbs.Weight
open Direct
variable {d n m r p q k s : ℕ} {x y z : Site d} {Λ I : Region d}
  {a b c C δ ε : ℝ}


def step (d : ℕ) := d+2
def budget (d : ℕ) : ℝ := 2^d

lemma budget_pos (d : ℕ) : 0 < budget d := by unfold budget;positivity

lemma step_le (n : ℕ) :
    (((n:ℝ)+3)^2)⁻¹ ≤ ((n:ℝ)+2)⁻¹ - ((n:ℝ)+3)⁻¹ := by
  rw [show ((n:ℝ)+2)⁻¹ - ((n:ℝ)+3)⁻¹ = (((n:ℝ)+2)*(n+3))⁻¹ by
    field_simp;ring]
  exact inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

lemma counted (d n : ℕ) :
    vol d n * (((n:ℝ)+3)^step d)⁻¹ ≤
      budget d * (((n:ℝ)+2)⁻¹-((n:ℝ)+3)⁻¹) := by
  have l : vol d n ≤ (2*((n:ℝ)+3))^d :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  apply (mul_le_mul_of_nonneg_right l (by positivity)).trans
  rw [mul_pow,step,pow_add,mul_inv,mul_assoc,←mul_assoc _ (_⁻¹),
    mul_inv_cancel₀ (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_left (step_le _) (budget_pos _).le

lemma series (d N : ℕ) :
    ∑ n ∈ range N, vol d n * (((n:ℝ)+3)^step d)⁻¹ ≤ budget d := by
  apply (sum_le_sum fun n _ => counted d n).trans
  rw [←mul_sum]
  apply mul_le_of_le_one_right (budget_pos _).le
  let f (i : ℕ) := ((i:ℝ)+2)⁻¹
  have k := sum_range_sub (fun i => -f i) N
  simp only [neg_sub_neg] at k
  have e (i : ℕ) : f (i+1) = ((i:ℝ)+3)⁻¹ := by
    unfold f
    push_cast
    ring
  simp_rw [e] at k
  apply le_trans k.le
  exact (sub_le_self _ (by unfold f;positivity)).trans (by norm_num [f])

end Gibbs.Weight
