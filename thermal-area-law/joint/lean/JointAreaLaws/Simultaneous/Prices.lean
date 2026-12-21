import JointAreaLaws.Simultaneous.Schedule

/-! One prefactor and one decay rate after reserving a third of the total strength for each possible layer at a site. The long lead loses a polynomial factor, absorbed beyond the crossover. -/
noncomputable section
namespace JointAreaLaws.Simultaneous
open Real Finset Gibbs Matrix CkgGap Equiv Scales
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {B : ℝ} {r a q : ℕ}

def prefactor := min (coefficient * exp (-exponent) / 2) (Plane.constant / (12*64))
def velocity := max (3*exponent) (3*(30*π + 13/Scales.cutoff))

theorem prefactor_pos : 0 < prefactor :=
  lt_min (by have := coefficient_pos;positivity) (by have := Plane.constant_pos;positivity)

theorem velocity_pos : 0 < velocity :=
  lt_of_lt_of_le (by have := exponent_pos;positivity) (le_max_left _ _)

theorem sqrt_triple (h : 0 < B) : √(3*B) ≤ 2*√B := by
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  gcongr
  exact le_trans (sqrt_le_sqrt (by norm_num : (3:ℝ) ≤ 2^2)) (sqrt_sq (by norm_num)).le

theorem lower_area (h : minimum ≤ B) : 1/2 * √(3*B) ≤ (↑(2*(side B+1):ℕ):ℝ) := by
  linarith [sqrt_triple (minimum_pos.trans_le h),(sides (enough h)).1]

theorem upper_area (h : minimum ≤ B) : (↑(2*(side B+1):ℕ):ℝ) ≤ 6*√(3*B) := by
  apply (sides (enough h)).2.trans
  gcongr;linarith [at_least h]

theorem compare_base (hb : minimum ≤ B) (a : ℕ) :
    prefactor*a*√(3*B) / (log (2+3*B))^power ≤
      (coefficient*a*√B / (log (2+B))^power)*exp (-exponent) := by
  have hx := minimum_pos.trans_le hb
  have h₁ := log_floor (enough hb)
  have h₂ : log (2+B) ≤ log (2+3*B) := log_le_log (by positivity) (by linarith)
  have h₃ := prefactor_pos
  have hc := coefficient_pos
  have hp := power_pos
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right
    (show prefactor ≤ coefficient*exp (-exponent)/2 from min_le_left _ _) (Nat.cast_nonneg a))
    (sqrt_triple hx) (sqrt_nonneg _) (by positivity)
  apply (div_le_div₀ (by positivity) ht (Real.rpow_pos_of_pos (by linarith : 0 < log (2+B)) power)
    (Real.rpow_le_rpow (by linarith) h₂ hp.le)).trans
  exact le_of_eq (by ring)

theorem compare_exp (hb : 0 < B) (h : (q:ℝ) ≤ r+B) :
    exp (-exponent) * exp (-velocity*r/(3*B)) ≤ exp (-exponent*q/B) := by
  rw [← exp_add,exp_le_exp]
  have hv : 3*exponent ≤ velocity := le_max_left _ _
  have hu := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) r)
  have he := mul_le_mul_of_nonneg_left h exponent_pos.le
  field_simp
  linarith

theorem near_rate (h : minimum ≤ B) (a : ℕ) (hq : (q:ℝ) ≤ r+B) :
    planeRate (3*B) prefactor velocity power a r ≤
      planeRate B coefficient exponent power a q := by
  unfold planeRate
  apply (mul_le_mul_of_nonneg_right (compare_base h a) (exp_pos _).le).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (compare_exp (minimum_pos.trans_le h) hq)
  have := coefficient_pos
  exact div_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans (log_floor (enough h))) _)

theorem large_exp (hb : 0 < B) (h : horizon B ≤ r) :
    B^13 * exp (-velocity*r/(3*B)) ≤ exp (-(30*π)*r/B) := by
  conv_lhs => lhs;rw [← exp_log hb,← Real.exp_nat_mul]
  rw [← exp_add,exp_le_exp]
  have hv : 3*(30*π + 13/Scales.cutoff) ≤ velocity := le_max_right _ _
  have hu := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) r)
  have hh := cutoff_pos
  unfold horizon at h
  push_cast
  field_simp
  field_simp at hu
  apply le_of_mul_le_mul_left _ hh
  linarith

theorem far_rate (h : minimum ≤ B) (ha : (a:ℝ) ≤ 6*√B) (hr : horizon B ≤ r) :
    planeRate (3*B) prefactor velocity power a r ≤ Layers.floor B r := by
  have hb := minimum_pos.trans_le h
  have hc := prefactor_pos
  have hf := Plane.constant_pos
  have hd : 1 ≤ log (2+3*B) :=
    (log_floor (enough h)).trans (log_le_log (by positivity) (by linarith))
  have ht : prefactor*a*√(3*B) / (log (2+3*B))^power ≤ Plane.constant*B/64 := by
    apply (div_le_self (by positivity) (one_le_rpow hd power_pos.le)).trans
    have hg : prefactor ≤ Plane.constant/(12*64) := min_le_right _ _
    apply (mul_le_mul (mul_le_mul hg ha (by positivity) (by positivity)) (sqrt_triple hb)
      (by positivity) (by positivity)).trans
    nlinarith [congrArg (fun z : ℝ => Plane.constant*z) (sq_sqrt hb.le)]
  rw [planeRate,Layers.floor]
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (large_exp hb hr) hf.le)


end JointAreaLaws.Simultaneous
