import JointAreaLaws.Rates.Plan

/-! The compressed dimension, rank and two error thresholds satisfy the full doubling criterion. Both the number of levels and precision loss are explicit. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Plan
variable (a : Plan) {Z : Type} [Fintype Z] [Nonempty Z]

def gate := (a.base:ℝ)*tiny a.area
def bulk := a.gate^2
def endCost := (a.L:ℝ)^2 * a.bulk
def duration := a.endCost + a.endCost + a.bulk
def cutoff := tiny (50*a.area)
def initial := tiny (20*a.area)

theorem gate_pos : 0 < a.gate := mul_pos a.base_pos (tiny_pos _)
theorem bulk_pos : 0 < a.bulk := pow_pos a.gate_pos _
theorem end_pos : 0 ≤ a.endCost := mul_nonneg (sq_nonneg _) a.bulk_pos.le
theorem duration_pos : 0 ≤ a.duration := add_nonneg (add_nonneg a.end_pos a.end_pos) a.bulk_pos.le

theorem bulk_exact : (a.ticks:ℝ)*a.bulk = (a.base:ℝ)^2 := by
  rw [ticks,levels,Kernel.ticks_eq,Nat.cast_pow,Nat.cast_ofNat,bulk,gate,mul_pow,tiny,
    Nat.mul_comm,pow_mul,mul_left_comm,inv_pow,mul_inv_cancel₀ (by positivity),mul_one]

theorem duration_small : 100000*(a.ticks*a.duration:ℝ) ≤ a.area := by
  have hx : (a.L:ℝ)^2 * (a.base:ℝ)^2 ≤ a.degree := by
    rw [base,degree];push_cast
    calc
      _ = (a.L:ℝ)^4 * a.u^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [a.largeR]) (by decide)) (sq_nonneg _)
  rw [duration,endCost,mul_add (a.ticks:ℝ),mul_add (a.ticks:ℝ),
    mul_left_comm (a.ticks:ℝ) ((a.L:ℝ)^2),bulk_exact]
  linarith [a.base_deg,a.degree_area]

theorem dim_bound : (a.dim:ℝ) ≤ exp ((a.area:ℝ)/4) := by
  rw [dim,Nat.cast_pow,Nat.cast_ofNat]
  exact bit_upper (by push_cast;linarith [a.length_area])

theorem capacity (hz : log (Fintype.card Z) ≤ a.base) :
    Fintype.card Z^2*(a.rank-1) ≤ a.dim := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.sub_le a.rank 1))
  have he : (Fintype.card Z:ℝ) ≤ 2^(2*a.length) :=
    (log_dim hz).trans (bit_lower (by push_cast;linarith [a.length_base]))
  have hh : Fintype.card Z ≤ 2^(2*a.length) := by exact_mod_cast he
  apply le_trans (Nat.mul_le_mul_right a.rank (Nat.pow_le_pow_left hh 2))
  rw [rank,dim,← pow_mul,← pow_add];exact le_of_eq (by congr 1;ring)

theorem rank_size : exp (10*a.length:ℝ) ≤ (a.rank:ℝ) := by
  rw [rank,Nat.cast_pow,Nat.cast_ofNat];exact bit_lower (by push_cast;linarith)

theorem root_power : exp (80*a.area:ℝ) ≤ √(a.rank:ℝ)^(8*(2*a.u)) := by
  have ht : exp (5*a.length:ℝ) ≤ √(a.rank:ℝ) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq,← exp_add,sq_sqrt (by positivity),show 5*a.length+5*(a.length:ℝ) = 10*a.length by ring]
    exact a.rank_size
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le ht _)
  rw [← exp_nat_mul,area];push_cast;exact le_of_eq (by ring_nf)

theorem drop (hz : log (Fintype.card Z) ≤ a.base) :
    (Fintype.card Z:ℝ)^2*(4*a.dim*a.cutoff) ≤ a.initial := by
  have hl := power_exp (log_dim hz) (Nat.cast_nonneg _) 2
    (y := 2*a.base) (by norm_num)
  have hd : 4*(a.dim:ℝ) ≤ exp (a.area:ℝ) :=
    mul_exp (bound_exp (by norm_num : (4:ℝ) ≤ 1+3)) a.dim_bound (by positivity) (by linarith [a.area_min])
  have hc : a.cutoff ≤ exp (-(25*a.area:ℝ)) := tiny_upper (by push_cast;linarith)
  have hi : exp (-(20*a.area:ℝ)) ≤ a.initial := tiny_lower (by push_cast;linarith)
  apply le_trans _ hi
  have hh := mul_le_mul hd hc (show 0 ≤ a.cutoff from (tiny_pos _).le) (exp_pos _).le
  rw [← exp_add] at hh
  apply mul_exp hl hh (mul_nonneg (by positivity) (tiny_pos _).le)
  linarith [a.prec_area,a.base_precR,a.area_min]

theorem small : 4^a.levels*a.initial ≤ 1 := by
  have hi : a.initial ≤ exp (-(10*a.area:ℝ)) := tiny_upper (by push_cast;linarith)
  rw [← exp_zero]
  exact mul_exp (four_pow _) hi (tiny_pos _).le (by rw [levels];push_cast;linarith [a.area_min])

theorem minor :
    exp (a.ticks*a.duration) / √(a.rank:ℝ)^(8*(2*a.u)) ≤ a.cutoff/2 := by
  have hl : exp (-(50*a.area:ℝ)) ≤ a.cutoff := tiny_lower (by push_cast;linarith)
  have hc := a.root_power
  have hd := (exp_pos _).trans_le hc
  rw [div_le_div_iff₀ hd (by norm_num)]
  apply le_trans _ (mul_le_mul hl hc (by positivity) (tiny_pos _).le)
  rw [← exp_add]
  exact mul_exp le_rfl (bound_exp (by norm_num : (2:ℝ) ≤ 1+1)) (by norm_num)
    (by linarith [a.duration_small,a.area_min])

theorem scan (hz : log (Fintype.card Z) ≤ a.base) :
    Scan.Budget Z (8*(2*a.u)) a.levels a.dim a.rank a.duration a.cutoff a.initial :=
  ⟨a.duration_pos,tiny_pos _,a.rank_pos,a.capacity hz,a.drop hz,a.small,a.minor⟩

end Plan


end JointAreaLaws.Rates
