import JointAreaLaws.Rates.Time

/-! Local amplitude, inverse and transfer costs. These are allowed to use more bits than the logarithm of the bond dimension. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Boundary Numeric
namespace Plan
variable (a : Plan) {b : ℝ} {A J : Type} [Fintype A] [Nonempty A] [Fintype J]

def logSize := (a.area:ℝ) + (a.base:ℝ)^3
def stepCost := a.bound^3 * exp (a.ticks*a.localStep)
def inverse := exp (2*a.ticks*a.localStep)
def fault := a.bound^3 * a.weight⁻¹
def squared := (a.weight^2)⁻¹*(a.bound^3)^2

theorem area_log : (a.area:ℝ) ≤ a.logSize := le_add_of_nonneg_right (by positivity)
theorem prec_log : (a.prec:ℝ) ≤ a.logSize := by linarith [a.area_log,a.prec_area,a.prec_min]
theorem log_min : 1000000 ≤ a.logSize := a.area_min.trans a.area_log

theorem log_size : 100000*a.logSize ≤ a.size := by
  have h1 : 1000000*(a.base:ℝ)^3 ≤ a.size := by
    have ht : (1000000:ℝ) ≤ (a.L:ℝ)^11 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.largeR 11)
    rw [base,size];push_cast
    calc
      _ ≤ (a.L:ℝ)^11 * (a.L*a.u:ℝ)^3 :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = (a.L:ℝ)^14 * a.u^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [a.wideR]) (by decide))
        (by positivity)
  rw [logSize];linarith [a.area_size]

theorem room : exp (1000*a.logSize) ≤ 2^a.size :=
  bit_lower (by linarith [a.log_size,a.log_min])

theorem step_le : a.stepCost ≤ exp (3*a.logSize) := by
  rw [stepCost,bound,local_sum,← exp_nat_mul,← exp_add,exp_le_exp,logSize];push_cast
  linarith [show (0:ℝ) ≤ (a.base:ℝ)^3 by positivity]

theorem step_pos : 0 < a.stepCost := by unfold stepCost bound;positivity
theorem inverse_pos : 0 < a.inverse := exp_pos _
theorem inverse_le : a.inverse ≤ exp (2*a.logSize) := by
  rw [inverse,mul_assoc,local_sum,exp_le_exp,logSize];linarith [a.area_min]

theorem fault_one : 1 ≤ a.fault :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ a.bound_one) ((one_le_inv₀ a.weight_pos).mpr a.weight_le)

theorem fault_le : a.fault ≤ exp (4*a.logSize) := by
  have he := power_exp (le_refl a.bound : a.bound ≤ exp a.area) (exp_pos _).le 3
    (y := 3*a.area) (by norm_num)
  exact mul_exp he a.cost_weight (inv_nonneg.mpr a.weight_pos.le)
    (by linarith [a.area_log,a.prec_area,a.prec_min])

theorem squared_eq : a.squared = a.fault^2 := by rw [squared,fault,mul_pow,inv_pow,mul_comm]
theorem squared_le : a.squared ≤ exp (8*a.logSize) := by
  rw [squared_eq];exact power_exp a.fault_le (zero_le_one.trans a.fault_one) 2 (by push_cast;linarith)

theorem inv_four : a.inverse^4 ≤ 2^a.size := by
  apply le_trans _ a.room
  exact power_exp a.inverse_le a.inverse_pos.le 4 (by push_cast;linarith [a.log_min])

theorem inv_square : exp (4*a.ticks*a.localStep) ≤ 2^a.size := by
  apply le_trans _ a.room
  rw [exp_le_exp,mul_assoc,a.local_sum]
  unfold logSize;linarith [a.area_min,show 0 ≤ (a.base:ℝ)^3 by positivity]

theorem Alphabet.physical_bound {a : Plan} (ha : Alphabet A a) :
    (Fintype.card (a.Physical A):ℝ) ≤ exp a.logSize := by
  apply log_dim;rw [physical_log]
  linarith [ha.register,a.base_precR,a.prec_log,a.log_min]

theorem Alphabet.local_score {a : Plan} (ha : Alphabet A a) :
    (Fintype.card (a.Physical A):ℝ)*a.stepCost^2 ≤ 2^a.size := by
  apply le_trans _ a.room
  exact mul_exp ha.physical_bound (power_exp a.step_le a.step_pos.le 2 le_rfl) (sq_nonneg _)
    (by push_cast;linarith [a.log_min])

theorem Alphabet.local_trace {a : Plan} (ha : Alphabet A a) :
    (Fintype.card (a.Physical A):ℝ)*a.stepCost^4 ≤ 2^a.size := by
  apply le_trans _ a.room
  exact mul_exp ha.physical_bound (power_exp a.step_le a.step_pos.le 4 le_rfl) (by positivity)
    (by push_cast;linarith [a.log_min])

end Plan


end JointAreaLaws.Rates
