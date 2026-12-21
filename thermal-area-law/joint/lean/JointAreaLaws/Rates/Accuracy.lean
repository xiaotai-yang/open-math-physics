import JointAreaLaws.Rates.Loss

/-! Amplification in the expansion over all sites and the partition function margin needed by a rounded conditional query. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process
namespace Plan
variable (a : Plan) {m : ℕ} {x : ℝ}

def margin := exp (-(20*a.prec:ℝ))
def tolerance := exp (-(4*a.prec:ℝ))
def error := exp (-(10*a.prec:ℝ))

theorem half_exp (x : ℝ) (hx : x ≤ -1) : exp x ≤ 1/2 := by
  rw [one_div,← exp_log (by norm_num : (0:ℝ)<2),← exp_neg,exp_le_exp]
  linarith [log_two_upper]

theorem target_small : a.target ≤ 1/2 := half_exp _ (by linarith [a.prec_min])
theorem margin_small : a.margin ≤ 1/2 := half_exp _ (by linarith [a.prec_min])
theorem tolerance_small : a.tolerance ≤ 1/2 := half_exp _ (by linarith [a.prec_min])

theorem relative_size (hm : (m:ℝ) ≤ exp a.prec) :
    m*(a.target/a.weight) ≤ exp (-(29*a.prec:ℝ)) := by
  rw [div_eq_mul_inv]
  have he := mul_le_mul_of_nonneg_left a.cost_weight a.target_pos.le
  unfold target at *
  rw [← exp_add] at he
  exact mul_exp hm he (by have := a.weight_pos;positivity) (by linarith)

theorem relative_small (hm : (m:ℝ) ≤ exp a.prec) : m*(a.target/a.weight) ≤ 1/2 :=
  (a.relative_size hm).trans (half_exp _ (by linarith [a.prec_min]))

theorem overhead_bound (hm : (m:ℝ) ≤ exp a.prec) (hx : 0 ≤ x) (he : x ≤ a.target) :
    overhead m a.target x a.weight ≤ a.margin := by
  have hh := overhead_le a.target_pos.le hx a.weight_pos (he.trans a.target_small) (a.relative_small hm)
  rw [mul_assoc 4] at hh
  apply hh.trans
  exact add_exp
    (mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) he hx
      (le_rfl : 1 + -(40*a.prec:ℝ) ≤ _))
    (mul_exp (bound_exp (by norm_num : (4:ℝ) ≤ 1+3)) (a.relative_size hm)
      (by have := a.weight_pos;have := a.target_pos;positivity) le_rfl)
    (by linarith [a.prec_min]) (by linarith [a.prec_min])

theorem discrepancy_le : Numeric.discrepancy a.margin a.margin ≤ exp (-(16*a.prec:ℝ)) := by
  have hv : 0 ≤ a.margin := (exp_pos _).le
  have h1 : a.margin^2 ≤ a.margin := by nlinarith [a.margin_small]
  have h2 : 2*a.margin ≤ exp (1+ -(20*a.prec:ℝ)) :=
    mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) le_rfl hv le_rfl
  have h3 : 2*a.margin*exp 2^2 ≤ exp (1+ -(20*a.prec:ℝ) + (2+2)) := by
    rw [sq,← exp_add];exact mul_exp h2 le_rfl (exp_pos _).le le_rfl
  exact add_exp (add_exp h1 h2 (by linarith : 1+ -(20*a.prec:ℝ) ≤ 2+ -(20*a.prec:ℝ))
    (by linarith)) h3 (by linarith [a.prec_min]) (by linarith [a.prec_min])

theorem discrepancy_specs :
    0 ≤ Numeric.discrepancy a.margin a.margin ∧ Numeric.discrepancy a.margin a.margin ≤ 1/2 :=
  ⟨by unfold Numeric.discrepancy margin;positivity,
    a.discrepancy_le.trans (half_exp _ (by linarith [a.prec_min]))⟩

theorem margin_log (hx : x ≤ a.margin) : x+2*Numeric.discrepancy a.margin a.margin ≤ a.error := by
  have hh := (mul_le_mul_of_nonneg_right (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
    a.discrepancy_specs.1).trans (mul_le_mul_of_nonneg_left a.discrepancy_le (exp_pos _).le)
  rw [← exp_add] at hh
  exact add_exp hx hh (by linarith [a.prec_min]) (by linarith [a.prec_min])

theorem query_mesh : a.error ≤ a.mesh^2/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  have ht := power_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) (by norm_num) 2
    (by norm_num : ((2:ℕ):ℝ)*1 ≤ 2)
  have hu : exp (-((a.base):ℝ)) ≤ a.mesh := tiny_lower le_rfl
  have hq := pow_le_pow_left₀ (exp_pos _).le hu 2
  rw [sq (exp _),← exp_add] at hq
  exact (mul_exp le_rfl (by norm_num at ht;exact ht) (by norm_num)
    (by linarith [a.base_precR,a.prec_min] : -(10*a.prec:ℝ)+2 ≤ -(a.base:ℝ)+ -a.base)).trans hq

theorem total_accuracy : a.error + a.tolerance ≤ exp (-((a.p:ℝ)+1)) :=
  add_exp le_rfl le_rfl (by linarith [a.prec_min,a.p_prec]) (by linarith [a.prec_min,a.p_prec])

end Plan


end JointAreaLaws.Rates
