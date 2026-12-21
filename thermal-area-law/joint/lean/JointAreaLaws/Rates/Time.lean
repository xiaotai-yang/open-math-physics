import JointAreaLaws.Rates.Nodes

/-! A total evolution budget uniform in the number of groups. The relevant duration is the time multiplied by the strength. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Field
namespace Plan
variable (a : Plan) {b c : ℝ} {z : ℂ} {m : ℕ}

def localStep := (a.base:ℝ)^3 / a.ticks
def wholeStep (m : ℕ) := m * a.localStep
def residue (m : ℕ) := stepLoss (a.wholeStep m)

theorem localStep_pos : 0 < a.localStep :=
  div_pos (pow_pos a.base_pos _) (by exact_mod_cast a.tick_pos)

theorem local_sum : a.ticks * a.localStep = (a.base:ℝ)^3 := by
  rw [localStep,mul_div_cancel₀ _ (by have := a.tick_pos;positivity)]

theorem cube_exp : (a.base:ℝ)^3 ≤ exp a.prec :=
  power_exp a.base_exp (Nat.cast_nonneg _) 3 (by push_cast;linarith [a.base_precR,a.base_min])

theorem localStep_small : a.localStep ≤ 1/2 := by
  apply a.small_step;rw [a.local_sum]
  exact a.cube_exp.trans (exp_le_exp.mpr (by linarith [a.prec_area,a.prec_min]))

theorem residue_nn (m : ℕ) : 0 ≤ a.ticks*a.residue m :=
  mul_nonneg (Nat.cast_nonneg _) (stepLoss_nonneg _)

theorem residue_bound (hm : (m:ℝ) ≤ exp a.prec) :
    a.ticks*a.residue m ≤ a.target := by
  apply a.time_error (mul_nonneg (Nat.cast_nonneg _) a.localStep_pos.le)
  rw [mul_left_comm,a.local_sum]
  exact mul_exp hm a.cube_exp (by positivity) (by linarith [a.prec_area,a.prec_min])

theorem pressure_budget (hm : (m:ℝ) ≤ exp a.prec) :
    overhead m a.target (a.ticks*a.residue m) a.weight ≤ a.margin :=
  a.overhead_bound hm (a.residue_nn _) (a.residue_bound hm)

theorem step_bound (hc : c ≤ a.base*b/5) (hb : 0 ≤ b)
    (hz : ‖z‖*b ≤ (a.base:ℝ)^2) :
    ‖a.slice z‖*(4*(2*a.link b)+4*c) ≤ a.localStep := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.tick_pos : 0 < (a.ticks:ℝ))
  rw [← mul_assoc,a.slice_norm,a.local_sum,link]
  have ha := mul_le_mul_of_nonneg_left hc (norm_nonneg z)
  have he := mul_le_mul_of_nonneg_left hz a.base_pos.le
  linarith [mul_nonneg (norm_nonneg z) (mul_nonneg a.base_pos.le hb)]

structure Window (a : Plan) (b : ℝ) (z : ℂ) : Prop where
  nonnegative : 0 ≤ b
  cold : b ≤ (a.u:ℝ)^2
  duration : ‖z‖*b ≤ (a.base:ℝ)^2
  lower : 1/4 ≤ z.re
  upper : z.re ≤ 1/2

theorem Window.re {a : Plan} (h : a.Window b z) : 0 < (a.slice z).re := by
  rw [slice_re];exact mul_pos a.dt_pos (by linarith [h.lower])

theorem Window.last {a : Plan} (h : a.Window b z) : a.ticks*(a.slice z).re < 1 := by
  rw [slice_sum];linarith [h.upper]

theorem Window.start {a : Plan} (h : a.Window b z) (hc : c ≤ a.base*b/5) :
    ‖a.slice z‖*(4*(2*a.link b)+4*c) ≤ a.localStep :=
  a.step_bound hc h.nonnegative h.duration

theorem fields_le (hb : 1 ≤ b) : a.fields b ≤ a.base*b/5 := by
  rw [fields];nlinarith [a.base_pos]

theorem weak_total (hm : (m:ℝ) ≤ exp a.prec)
    (hb : b ≤ 1) :
    exp (m*(a.weight^2*exp (3*(2*a.link b)))) ≤ 1+a.tolerance := by
  have he : 3*(2*a.link b) ≤ a.prec := by
    unfold link; nlinarith [a.base_precR,a.base_pos]
  have hw := power_exp a.weight_upper a.weight_pos.le 2
    (y := -(10*a.prec:ℝ)) (by push_cast;linarith)
  have h₀ := mul_exp hm (mul_exp hw (exp_le_exp.mpr he) (exp_pos _).le
    (by linarith : -(10*a.prec:ℝ)+a.prec ≤ -(9*a.prec:ℝ))) (by positivity)
    (by linarith : (a.prec:ℝ)+ -(9*a.prec:ℝ) ≤ -(8*a.prec:ℝ))
  apply (exp_le_exp.mpr h₀).trans
  apply (small_exp (exp_pos _).le (half_exp _ (by linarith [a.prec_min]))).trans
  exact add_le_add le_rfl (mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
    le_rfl (exp_pos _).le (by linarith [a.prec_min]))

end Plan


end JointAreaLaws.Rates
