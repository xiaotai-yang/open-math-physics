import Gibbs.Endpoint.Positive

/-! # The modulus of the disk coordinate on the real interval -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

def arc (x : ℝ) := Complex.exp (↑(π*x)*I)

def disk (x : ℝ) := (arc x - I)/(arc x + I)

lemma arc_im (x : ℝ) : (arc x).im = sin (π*x) := Complex.exp_ofReal_mul_I_im _

lemma sine (h : 0 < x) (k : x < 1) : 0 < sin (π*x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h) (mul_lt_of_lt_one_right pi_pos k)

lemma lengths (x : ℝ) :
    Complex.normSq (arc x - I) = 2*(1-sin (π*x)) ∧
    Complex.normSq (arc x + I) = 2*(1+sin (π*x)) := by
  have t : Complex.normSq (arc x) = 1 := by
    rw [Complex.normSq_eq_norm_sq,arc,Complex.norm_exp]
    simp
  simp only [Complex.normSq_sub,Complex.normSq_add,t,Complex.normSq_I,Complex.conj_I,
    mul_neg,Complex.neg_re,Complex.mul_I_re,neg_neg,arc_im]
  constructor <;> ring

lemma norm_disk (x : ℝ) : ‖disk x‖^2 = (1-sin (π*x))/(1+sin (π*x)) := by
  rw [←Complex.normSq_eq_norm_sq,disk,Complex.normSq_div,
    (lengths x).1,(lengths x).2,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma disk_in (h : 0 < x) (k : x < 1) : disk x ∈ Metric.ball (0:ℂ) 1 := by
  have v := sine h k
  have u : ‖disk x‖^2 < 1 := by
    rw [norm_disk]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  rw [Metric.mem_ball,dist_zero_right]
  nlinarith

end Gibbs.Endpoint
