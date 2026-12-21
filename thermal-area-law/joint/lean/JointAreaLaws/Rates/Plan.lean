import JointAreaLaws.Rates.Binary

/-! Integer scales shared by both simulation algorithms. The spatial width and accuracy are independent inputs to this part of the construction. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

structure Plan where
  L : ℕ
  u : ℕ
  p : ℕ
  large : 1000 ≤ L
  wide : 100 ≤ u
  accuracy : p ≤ u^2

namespace Plan

variable (a : Plan)

def base := a.L*a.u
def prec := a.L*(a.u+a.p)
def degree := a.L^6*a.u^2
def length := a.L^10*a.u
def area := a.length*a.u
def levels := 2*a.area
def ticks := Kernel.ticks a.levels
def rank := 2^(20*a.length)
def dim := 2^(24*a.length)
def size := a.L^14*a.u^4
def pen := 10*a.prec
def weight := tiny a.pen
def mesh := tiny a.base
def steps := 2^(4*a.base)

theorem largeR : (1000:ℝ) ≤ a.L := by exact_mod_cast a.large
theorem wideR : (100:ℝ) ≤ a.u := by exact_mod_cast a.wide
theorem accR : (a.p:ℝ) ≤ (a.u:ℝ)^2 := by exact_mod_cast a.accuracy

theorem base_min : (100000:ℝ) ≤ a.base := by
  rw [base,Nat.cast_mul]
  nlinarith [mul_le_mul a.largeR a.wideR (by norm_num) (Nat.cast_nonneg _)]

theorem base_pos : 0 < (a.base:ℝ) := by linarith [a.base_min]

theorem base_prec : a.base ≤ a.prec := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
theorem base_precR : (a.base:ℝ) ≤ a.prec := by exact_mod_cast a.base_prec
theorem prec_min : (100000:ℝ) ≤ a.prec := a.base_min.trans a.base_precR

theorem p_prec : (a.p:ℝ) ≤ a.prec := by
  rw [prec,Nat.cast_mul,Nat.cast_add]
  exact (le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (by linarith [a.largeR]))

theorem base_deg : 1000000*(a.base:ℝ)^2 ≤ a.degree := by
  have he : (1000000:ℝ) ≤ (a.L:ℝ)^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.largeR 4)
  rw [base,degree]
  push_cast
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ ((a.L:ℝ)*a.u)^2)).trans_eq (by ring)

theorem prec_deg : 100000*(a.prec:ℝ) ≤ a.degree := by
  have ht : (a.prec:ℝ) ≤ (a.base:ℝ)^2 := by
    rw [prec,base];push_cast
    have he : (a.u:ℝ)+a.p ≤ a.L*(a.u:ℝ)^2 := by
      nlinarith [a.accR,a.wideR,mul_le_mul_of_nonneg_right a.largeR (sq_nonneg (a.u:ℝ))]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans_eq (by ring)
  nlinarith [a.base_deg]

theorem degree_area : 1000000*(a.degree:ℝ) ≤ a.area := by
  have he : (1000000:ℝ) ≤ (a.L:ℝ)^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.largeR 4)
  rw [degree,area,length];push_cast
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (a.L:ℝ)^6*a.u^2)).trans_eq (by ring)

theorem prec_area : 1000000*(a.prec:ℝ) ≤ a.area := by
  linarith [a.prec_deg,a.degree_area]

theorem area_min : (1000000:ℝ) ≤ a.area := by linarith [a.prec_min,a.prec_area]

theorem area_size : 1000000*(a.area:ℝ) ≤ a.size := by
  have he : (1000000:ℝ) ≤ (a.L:ℝ)^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a.largeR 4)
  rw [area,length,size];push_cast
  calc
    _ ≤ (a.L:ℝ)^4 * ((a.L:ℝ)^10 * a.u*a.u) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = (a.L:ℝ)^14 * a.u^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [a.wideR]) (by decide))
      (by positivity)

theorem size_pos : 0 < a.size := by
  exact_mod_cast (show (0:ℝ) < a.size by linarith [a.area_min,a.area_size])

theorem length_base : (a.base:ℝ) ≤ a.length := by
  rw [base,length];push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_self_pow₀ (by linarith [a.largeR]) (by decide)

theorem length_area : 100*(a.length:ℝ) ≤ a.area := by
  rw [area,Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left a.wideR (Nat.cast_nonneg _)

theorem weight_pos : 0 < a.weight := tiny_pos _
theorem weight_le : a.weight ≤ 1 := Numeric.penalty_le _
theorem weight_upper : a.weight ≤ exp (-(5*a.prec:ℝ)) := tiny_upper (by rw [pen];push_cast;linarith)
theorem weight_lower : exp (-(10*a.prec:ℝ)) ≤ a.weight := tiny_lower (by rw [pen];push_cast;linarith)
theorem cost_weight : a.weight⁻¹ ≤ exp (10*a.prec:ℝ) := by
  rw [weight,tiny,inv_inv];exact bit_upper (by rw [pen];push_cast;linarith)

theorem ticks_lower : exp a.area ≤ (a.ticks:ℝ) := by
  rw [ticks,Kernel.ticks_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact bit_lower (by rw [levels];push_cast;linarith)
theorem ticks_upper : (a.ticks:ℝ) ≤ exp (2*a.area:ℝ) := by
  rw [ticks,Kernel.ticks_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact bit_upper (by rw [levels];push_cast;linarith)

theorem dim_pos : 0 < a.dim := by unfold dim;positivity
theorem rank_pos : 0 < a.rank := by unfold rank;positivity
theorem tick_pos : 0 < a.ticks := Kernel.ticks_pos _
instance : NeZero a.dim := ⟨a.dim_pos.ne'⟩

end Plan


end JointAreaLaws.Rates
