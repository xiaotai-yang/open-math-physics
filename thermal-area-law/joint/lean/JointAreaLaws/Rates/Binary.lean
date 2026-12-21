import JointAreaLaws.Numeric.Queries
import JointAreaLaws.Numeric.Quotient

/-! Elementary conversions used to give integer choices for the algorithmic parameters. -/
noncomputable section
namespace JointAreaLaws.Rates
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {x y z : ℝ}

theorem log_two_lower : (1:ℝ)/2 ≤ log 2 := by
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at he;linarith

theorem log_two_upper : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem bit (n : ℕ) : (2:ℝ)^n = exp (n*log 2) := by
  rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]

theorem bit_upper {n : ℕ} (h : (n:ℝ) ≤ x) : (2:ℝ)^n ≤ exp x := by
  rw [bit,exp_le_exp]
  exact (mul_le_of_le_one_right (by positivity) log_two_upper).trans h

theorem bit_lower {n : ℕ} (h : 2*x ≤ (n:ℝ)) : exp x ≤ (2:ℝ)^n := by
  rw [bit,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) n)]

def tiny (n : ℕ) := (2^n:ℝ)⁻¹

theorem tiny_pos (n : ℕ) : 0 < tiny n := by unfold tiny;positivity
theorem tiny_upper {n : ℕ} (h : 2*x ≤ (n:ℝ)) : tiny n ≤ exp (-x) := by
  rw [tiny,exp_neg];exact inv_anti₀ (exp_pos _) (bit_lower h)
theorem tiny_lower {n : ℕ} (h : (n:ℝ) ≤ x) : exp (-x) ≤ tiny n := by
  rw [tiny,exp_neg];exact inv_anti₀ (by positivity) (bit_upper h)

theorem bound_exp (h : x ≤ 1+y) : x ≤ exp y := h.trans (by rw [add_comm];exact add_one_le_exp _)

theorem add_exp {p q : ℝ} (hp : p ≤ exp x) (hq : q ≤ exp y)
    (ha : 1+x ≤ z) (hb : 1+y ≤ z) : p+q ≤ exp z := by
  have ht : p ≤ exp (z-1) := hp.trans (exp_le_exp.mpr (by linarith))
  have hu : q ≤ exp (z-1) := hq.trans (exp_le_exp.mpr (by linarith))
  apply (add_le_add ht hu).trans
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (bound_exp (by norm_num : (2:ℝ) ≤ 1+1))
    (exp_pos (z-1)).le).trans_eq (by rw [← exp_add];ring_nf)

theorem mul_exp {p q : ℝ} (hp : p ≤ exp x) (hq : q ≤ exp y)
    (hq0 : 0 ≤ q) (ha : x+y ≤ z) : p*q ≤ exp z :=
  (mul_le_mul hp hq hq0 (exp_pos _).le).trans (by rw [← exp_add];exact exp_le_exp.mpr ha)

theorem power_exp {p : ℝ} (hp : p ≤ exp x) (hp' : 0 ≤ p) (n : ℕ)
    (ha : n*x ≤ y) : p^n ≤ exp y := by
  apply (pow_le_pow_left₀ hp' hp n).trans
  rw [← exp_nat_mul];exact exp_le_exp.mpr ha

theorem four_pow (n : ℕ) : (4:ℝ)^n ≤ exp (2*n) := by
  rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact bit_upper (by simp)

theorem exp_mul_le_of_log {x y a : ℝ} (ha : 0 < a) (hh : x+log a ≤ y) :
    exp x * a ≤ exp y := by
  rw [← log_le_iff_le_exp (by positivity),log_mul (exp_pos _).ne' ha.ne',log_exp];exact hh

theorem log_dim {X : Type} [Fintype X] [Nonempty X] (h : log (Fintype.card X) ≤ x) :
    (Fintype.card X:ℝ) ≤ exp x := (log_le_iff_le_exp (by positivity)).mp h

theorem card_cap (u : ℕ) :
    (↑(2^u:ℕ):ℝ) = exp (u*log 2) := by push_cast;apply bit


end JointAreaLaws.Rates
