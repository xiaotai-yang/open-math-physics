import JointAreaLaws.Input.Lengths
import JointAreaLaws.Simulation
import JointAreaLaws.Rates.Plan

/-! How the front-end binary precision relates to the target error and the range of the encoded real numbers. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {a n p q : ℕ} {b τ ε : ℝ}

structure Requested (a n : ℕ) (b τ ε : ℝ) (p q : ℕ) : Prop where
  hb : 0 < b
  tolerance : Tolerance n ε
  digits : p = precision a n b τ ε
  amount : q = accuracy ε

namespace Requested
variable (h : Requested a n b τ ε p q)
include h

theorem eps : 0 < ε := h.tolerance.1
theorem eps_lt : ε < 1 := h.tolerance.2.1
theorem ratio : 2 ≤ n/ε := h.tolerance.2.2
theorem sites : (1:ℝ) ≤ n := by
  have hv : (0:ℝ) < n := by linarith [(le_div_iff₀ h.eps).mp h.ratio,h.eps]
  exact_mod_cast (show 1 ≤ n by exact_mod_cast hv)

theorem width : 2 < 2+b+|τ| := by linarith [h.hb,abs_nonneg τ]
theorem ratio_pos : 0 < (n:ℝ)*(2+b+|τ|)/ε := by have := h.hb;have := h.eps;have := h.sites;positivity
theorem ratio_ge : 1 ≤ (n:ℝ)*(2+b+|τ|)/ε := by
  rw [mul_div_right_comm]
  nlinarith [h.ratio,h.width]
theorem precision_le : a ≤ p := by rw [h.digits,precision];omega
theorem accuracy_le : q ≤ p := by
  rw [h.amount,h.digits,precision,accuracy]
  refine le_trans (Nat.ceil_mono ?_) (Nat.le_add_left _ _)
  refine div_le_div_of_nonneg_right (log_le_log (one_div_pos.mpr h.eps) ?_) (by linarith [log_two_lower])
  exact div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le h.sites
    (by linarith [h.width])) h.eps.le

theorem scale :
    2^a*((n:ℝ)*(2+b+|τ|)/ε) ≤ 2^p := by
  have ht : log ((n:ℝ)*(2+b+|τ|)/ε) ≤
      ⌈log ((n:ℝ)*(2+b+|τ|)/ε)/log 2⌉₊ * log 2 :=
    (div_le_iff₀ (by linarith [log_two_lower] : (0:ℝ)<log 2)).mp (Nat.le_ceil _)
  rw [h.digits,precision,pow_add]
  exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp h.ratio_pos).mp ht |>.trans_eq (bit _).symm)
    (by positivity)

theorem scale' : (n:ℝ)*(2+b+|τ|)/ε ≤ 2^p :=
  (le_mul_of_one_le_left h.ratio_pos.le (one_le_pow₀ (by norm_num))).trans h.scale

theorem small : (n:ℝ)*(2+b+|τ|)*tiny p ≤ ε*tiny a := by
  have ht := h.scale
  rw [← mul_div_assoc,div_le_iff₀ h.eps] at ht
  unfold tiny
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem big : 2+b+|τ| ≤ 2^p := by
  apply le_trans _ h.scale'
  rw [mul_div_right_comm]
  exact le_mul_of_one_le_left (by linarith [h.width]) (by linarith [h.ratio])

theorem b_le : b ≤ 2^p := by linarith [h.big,abs_nonneg τ]
theorem time_le : |τ| ≤ 2^p := by linarith [h.big,h.hb]

theorem length_le : n < 2^p := by
  have hv := (div_le_iff₀ h.eps).mp h.scale'
  have he : (n:ℝ) < 2^p :=
    (lt_mul_of_one_lt_right (by linarith [h.sites] : (0:ℝ)<n)
      (by linarith [h.width] : 1 < 2+b+|τ|)).trans_le
        (hv.trans (mul_le_of_le_one_right (by positivity) h.eps_lt.le))
  exact_mod_cast he

theorem x_min : 1/2 ≤ accuracyScale n ε :=
  log_two_lower.trans (log_le_log (by norm_num) h.ratio)

theorem upper : (p:ℝ) ≤ a + 2*(accuracyScale n ε + log (2+b+|τ|)) + 1 := by
  have hm := Nat.ceil_lt_add_one (div_nonneg (log_nonneg h.ratio_ge)
    (by linarith [log_two_lower] : (0:ℝ) ≤ log 2))
  have he : log (n*(2+b+|τ|)/ε)/log 2 ≤ 2*log (n*(2+b+|τ|)/ε) := by
    rw [div_le_iff₀ (by linarith [log_two_lower] : (0:ℝ) < log 2)]
    nlinarith [log_nonneg h.ratio_ge,log_two_lower]
  have eq : log (n*(2+b+|τ|)/ε) = accuracyScale n ε + log (2+b+|τ|) := by
    rw [mul_div_right_comm,log_mul (by linarith [h.ratio] : n/ε ≠ 0)
      (by linarith [h.width] : 2+b+|τ| ≠ 0)]
    rfl
  rw [h.digits,precision,Nat.cast_add,← eq]
  linarith

end Requested

def readReal (p : ℕ) (z : ℤ) : ℚ := z / (2:ℚ)^p
def raised (p : ℕ) (z : ℤ) : ℚ := readReal p (z+1)
def beta (p : ℕ) (b : ℝ) := raised p (digit p b)
def time (p : ℕ) (τ : ℝ) := readReal p (digit p τ)

theorem read_error (p : ℕ) (z : ℝ) : (time p z:ℝ) ≤ z ∧ z < (time p z:ℝ) + tiny p := by
  unfold time readReal digit tiny
  push_cast
  have hp := Int.lt_floor_add_one (z*2^p)
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)
  rw [← one_div,← add_div,lt_div_iff₀ (by positivity)]
  exact hp

theorem read_abs (p : ℕ) (z : ℝ) : |(time p z:ℝ)-z| ≤ tiny p := by
  rw [abs_le];constructor <;> linarith [(read_error p z).1,(read_error p z).2,tiny_pos p]

theorem raised_eq (p : ℕ) (b : ℝ) : (beta p b:ℝ) = (time p b:ℝ) + tiny p := by
  unfold beta time raised readReal tiny
  push_cast;ring

theorem beta_error (p : ℕ) (b : ℝ) : b ≤ (beta p b:ℝ) ∧ (beta p b:ℝ) ≤ b + tiny p := by
  rw [raised_eq]
  exact ⟨(read_error _ _).2.le,add_le_add_left (read_error _ _).1 _⟩


end JointAreaLaws.Input
