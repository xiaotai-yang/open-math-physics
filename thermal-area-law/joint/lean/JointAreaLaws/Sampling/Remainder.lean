import JointAreaLaws.Sampling.Exact

/-! Error bounds for extrapolating a bounded holomorphic function by a finite formula. The number of nodes is linear in the desired log accuracy at fixed disk radius. -/
noncomputable section
namespace JointAreaLaws.Sampling
open Real Finset Filter
open scoped Topology
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {f : ℂ → ℂ} {M : ℝ} {w : ℂ} {k : ℕ}

theorem short_tail (f : ℂ → ℂ) (h : Disk f M) {z : ℂ} (hz : ‖z‖ ≤ 1/radius) (k : ℕ) :
    ‖f z - trunc f (2*k+1) z‖ ≤ M * (2^((32:ℕ)*k):ℝ)⁻¹ := by
  have hg := radius_ge
  have hr : 1/radius ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hg
  have hp := h.nonneg
  have hh : (1-1/radius)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)];linarith
  apply (h.remainder _ hz (by linarith)).trans
  rw [pow_succ,mul_assoc M]
  have he : (1/radius)^(2*k) = (2^(32*k):ℝ)⁻¹ := by
    rw [one_div,inv_pow,show radius = 2^16 by norm_num [radius],← pow_mul,
      show 16*(2*k) = 32*k by omega]
  rw [he,mul_assoc]
  have h₁ := mul_le_mul hr hh (inv_nonneg.mpr (by linarith) : 0 ≤ (1-1/radius)⁻¹) (by norm_num)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (by linarith)) hp

theorem projection_error (h : Disk f M) (hk : 0 < k) (hw : ‖w‖ ≤ 1) :
    ‖operator k w f - trunc f k w‖ ≤ M / (2:ℝ)^k := by
  have hp := h.nonneg
  rw [operator,← recover (n := 2*k) (by omega) (by omega),← sum_sub_distrib]
  have he (i) (hi : i ∈ range (2*k+1)) :
      ‖f (loc (2*k) i)*factor k (2*k) i w -
        trunc f (2*k+1) (loc (2*k) i)*factor k (2*k) i w‖ ≤
      M * (2^(32*k):ℝ)⁻¹ * ‖factor k (2*k) i w‖ := by
    rw [← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (short_tail f h (loc_size (by omega)
      (Nat.le_of_lt_succ (mem_range.mp hi))) _) (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum he).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (weight hw k) (by positivity :
    0 ≤ M * (2^(32*k):ℝ)⁻¹)).trans
  rw [mul_assoc,← div_eq_inv_mul,div_eq_mul_inv M]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem tail_power {a v : ℝ} (ha : 1 ≤ a) (hw : ‖w‖ < 1) (hb : (1-‖w‖)⁻¹ ≤ a)
    (hk : a*(v+a) ≤ k) : ‖w‖^k * (1-‖w‖)⁻¹ ≤ exp (-v) := by
  have hp : 0 < a := by linarith
  have hg : ‖w‖ ≤ exp (-1/a) := by
    have he := (inv_le_comm₀ (by linarith) hp).mp hb
    apply le_trans _ (add_one_le_exp _)
    rw [neg_div,one_div];linarith
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hg _) hb
    (by have : 0 < 1-‖w‖ := by linarith
        positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul]
  apply (mul_le_mul_of_nonneg_left (show a ≤ exp a by linarith [add_one_le_exp a])
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,← mul_div_assoc];field_simp;linarith

theorem interpolation (h : Disk f M) {a v : ℝ} (ha : 1 ≤ a) (hw : ‖w‖ < 1)
    (hb : (1-‖w‖)⁻¹ ≤ a) (hk : a*(v+a) ≤ k) (hk' : 2*v ≤ k) (hp : 0 < k) :
    ‖operator k w f - f w‖ ≤ 2*exp (-v) * M := by
  have hM := h.nonneg
  have he : 1/(2:ℝ)^k ≤ exp (-v) := by
    rw [← log_le_iff_le_exp (by positivity),one_div,log_inv,log_pow]
    have h₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at h₂
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (trunc f k w) _).trans
  have hc := h.remainder k le_rfl hw
  rw [mul_assoc] at hc
  have ht := hc.trans (mul_le_mul_of_nonneg_left (tail_power ha hw hb hk) hM)
  rw [norm_sub_rev (trunc f k w)]
  have hg := projection_error h hp hw.le
  have hh := mul_le_mul_of_nonneg_left he hM
  rw [mul_one_div] at hh
  linarith


end JointAreaLaws.Sampling
