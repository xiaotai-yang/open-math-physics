import JointAreaLaws.Rates.Budget

/-! The time discretization and compression errors pay for all interpolation coefficients. The same local budget covers direct weak evolution. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Process Channel Kernel
namespace Plan

variable (a : Plan) {x : ℝ}

def extent := 2*a.gate^2 + a.bulk
def gridError := 50*(a.prec:ℝ)
def localError := localLoss a.levels a.bulk a.endCost a.endCost a.initial a.extent
def target := exp (-(40*a.prec:ℝ))

theorem target_pos : 0 < a.target := exp_pos _

theorem small_step (hx : a.ticks*x ≤ exp ((a.area:ℝ)/10)) : x ≤ 1/2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.tick_pos : 0 < (a.ticks:ℝ))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
  exact (mul_exp hx (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) (by norm_num) (by
    linarith [a.area_min] : (a.area:ℝ)/10+1 ≤ a.area)).trans a.ticks_lower

theorem quadratic (h0 : 0 ≤ x) (hx : a.ticks*x ≤ exp ((a.area:ℝ)/10))
    {v : ℝ} (hv : v ≤ (a.area:ℝ)/10) :
    a.ticks*(2*x^2)*exp v ≤ exp (-((a.area:ℝ)/2)) := by
  have he := power_exp hx (by positivity) 2 (y := (a.area:ℝ)/5) (by push_cast;linarith)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr a.tick_pos : 0 < (a.ticks:ℝ))
  calc
    _ = 2 * (a.ticks*x)^2 * exp v := by ring
    _ ≤ exp ((a.area:ℝ)/5 + 1 + v) := mul_exp
      (mul_exp (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) he (by positivity) (by linarith :
        (1:ℝ)+a.area/5 ≤ a.area/5+1)) le_rfl (exp_pos _).le le_rfl
    _ ≤ exp (a.area + -((a.area:ℝ)/2)) := exp_le_exp.mpr (by linarith [a.area_min])
    _ ≤ _ := by rw [exp_add];exact mul_le_mul_of_nonneg_right a.ticks_lower (exp_pos _).le

theorem time_error (h0 : 0 ≤ x) (hx : a.ticks*x ≤ exp ((a.area:ℝ)/10)) :
    a.ticks*stepLoss x ≤ a.target := by
  rw [stepLoss,← mul_assoc]
  exact (a.quadratic h0 hx (by linarith [a.small_step hx,a.area_min] : x+x ≤ (a.area:ℝ)/10)).trans
    (exp_le_exp.mpr (by linarith [a.prec_area,a.prec_min]))

theorem node_error : Node.allowance a.levels a.bulk a.endCost a.endCost a.initial ≤
    exp (-((a.area:ℝ)/2)) := by
  have hhi : a.initial ≤ exp (-(10*a.area:ℝ)) := tiny_upper (by push_cast;linarith)
  have hf := mul_le_mul (four_pow a.levels) hhi (tiny_pos _).le (exp_pos _).le
  rw [← exp_add] at hf
  have ht : 2*(a.levels:ℝ) = 4*a.area := by rw [levels];push_cast;ring
  unfold Node.allowance
  change exp (a.ticks*a.endCost) * exp (a.ticks*a.endCost) *
    (4^a.levels*a.initial * exp (a.ticks*a.duration)) ≤ _
  rw [← exp_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hf (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,← exp_add,exp_le_exp]
  have he : (a.ticks:ℝ)*a.endCost ≤ a.ticks*a.duration := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold duration;linarith [a.end_pos,a.bulk_pos]
  linarith [a.duration_small,a.area_min]

theorem extent_size : a.ticks*a.extent ≤ exp ((a.area:ℝ)/10) := by
  have he : a.ticks*a.extent = 3*(a.base:ℝ)^2 := by
    rw [← bulk_exact,extent,bulk];ring
  rw [he]
  exact bound_exp (by linarith [a.base_deg,a.degree_area])

theorem local_error : a.localError ≤ exp (-((a.area:ℝ)/3)) := by
  have he := a.quadratic (show 0 ≤ a.extent by unfold extent bulk;positivity)
    a.extent_size (show a.ticks*a.extent ≤ (a.area:ℝ)/10 by
      rw [extent,← show a.bulk = a.gate^2 from rfl,mul_add,mul_left_comm (a.ticks:ℝ),bulk_exact]
      linarith [a.base_deg,a.degree_area])
  exact add_exp a.node_error he (by linarith [a.area_min]) (by linarith [a.area_min])

theorem direct : a.localError ≤ a.target :=
  a.local_error.trans (exp_le_exp.mpr (by linarith [a.prec_area,a.prec_min]))

theorem amp : (2:ℝ)^(29*a.degree) ≤ exp ((a.area:ℝ)/1000) :=
  bit_upper (by push_cast;linarith [a.degree_area])

theorem filtered : filterLoss a.degree a.gridError a.localError ≤ a.target := by
  have h₀ : 0 ≤ a.localError := by
    have h := tiny_pos (20*a.area)
    unfold localError localLoss Node.allowance initial;positivity
  apply add_exp
    (mul_le_mul a.amp a.local_error h₀ (exp_pos _).le |>.trans_eq (exp_add _ _).symm)
    (mul_le_mul_of_nonneg_right (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
      (exp_pos (-a.gridError)).le |>.trans_eq (exp_add _ _).symm)
  · linarith [a.prec_min,a.prec_area]
  unfold gridError;linarith [a.prec_min]

end Plan


end JointAreaLaws.Rates
