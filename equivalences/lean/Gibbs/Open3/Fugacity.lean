import Gibbs.Open3.OrientationGain

/-! # The holomorphic field parameter on the unit disk -/
noncomputable section
open Real Metric
namespace Gibbs.Open3.Tube
variable {r R m a : ℝ} {z u v t x y A B : ℂ} {n : ℕ}

def fugacity (a : ℝ) (z : ℂ) : ℂ := exp (-a) * Complex.exp z
def initial (a : ℝ) (n : ℕ) (v : ℂ) := exp (-a*n + v.re)

@[simp] lemma fugacity_zero (a : ℝ) : fugacity a 0 = exp (-a) := by simp [fugacity]
lemma fugacity_ne (a : ℝ) (z : ℂ) : fugacity a z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne') (Complex.exp_ne_zero _)

lemma fugacity_norm (a : ℝ) (z : ℂ) : ‖fugacity a z‖ = exp (-a + z.re) := by
  rw [fugacity,norm_mul,Complex.norm_of_nonneg (exp_pos _).le,Complex.norm_exp,exp_add]

lemma fugacity_le (a : ℝ) (h : ‖z‖ ≤ 1) : ‖fugacity a z‖ ≤ exp (-a+1) := by
  rw [fugacity_norm,exp_le_exp]
  exact add_le_add le_rfl ((Complex.re_le_norm _).trans h)

lemma fugacity_inv (a : ℝ) (h : ‖z‖ ≤ 1) : ‖(fugacity a z)⁻¹‖ ≤ exp (a+1) := by
  rw [norm_inv,fugacity_norm,← exp_neg,exp_le_exp]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1]

lemma fugacity_lt (i : 10 ≤ a) (h : ‖z‖ ≤ 1) : ‖fugacity a z‖ < 1 :=
  (fugacity_le a h).trans_lt (exp_lt_one_iff.mpr (by linarith))

lemma fugacity_diff (a : ℝ) (z : ℂ) : DifferentiableAt ℂ (fugacity a) z :=
  Complex.differentiableAt_exp.const_mul _

lemma exp_small {r : ℝ} (h : r ≤ -1) : exp r ≤ 1/2 := by
  refine (exp_le_exp.mpr h).trans ?_
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

lemma initial_pos (a : ℝ) (n : ℕ) (v : ℂ) : 0 < initial a n v := exp_pos _

lemma initial_bound (a : ℝ) (h : ‖v‖ ≤ n / 100) :
    exp (-(a+1)*n) ≤ initial a n v ∧ initial a n v ≤ exp (-(a-1)*n) := by
  obtain ⟨l,r⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  unfold initial
  rw [exp_le_exp,exp_le_exp]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

lemma initial_small (i : 10 ≤ a) (k : 1 ≤ n) (h : ‖v‖ ≤ n / 100) :
    initial a n v * exp 6 ≤ 1/2 := by
  have y : 1 ≤ (n:ℝ) := by exact_mod_cast k
  apply (mul_le_mul_of_nonneg_right (initial_bound a h).2 (exp_pos _).le).trans
  rw [← exp_add]
  exact exp_small (by nlinarith)

lemma initial_le (i : 10 ≤ a) (k : 1 ≤ n) (h : ‖v‖ ≤ n / 100) :
    initial a n v ≤ 1/2 :=
  (le_mul_of_one_le_right (initial_pos ..).le (one_le_exp (by norm_num))).trans
    (initial_small i k h)

lemma initial_eq (a : ℝ) (n : ℕ) (h : v.im = 0) :
    relative (exp (-a)) n v = (initial a n v : ℂ) := by
  have e : (v.re : ℂ) = v := Complex.ext rfl h.symm
  rw [relative,← Complex.ofReal_pow,← Real.exp_nat_mul,initial,exp_add,mul_comm (-a),
    Complex.ofReal_mul,Complex.ofReal_exp v.re,e]

theorem real_sign (i : 10 ≤ a) (k : 1 ≤ n) (h : ‖v‖ ≤ n / 100) (e : v.im = 0) :
    ‖relative (exp (-a)) n v‖ ≤ 1/2 ∧ contrast (relative (exp (-a)) n v) ≤ 0 := by
  rw [initial_eq a n e]
  have u : ‖(initial a n v : ℂ)‖ ≤ 1/2 := by
    rw [Complex.norm_of_nonneg (initial_pos ..).le]
    exact initial_le i k h
  exact ⟨u,contrast_of u (initial_pos ..).le⟩

end Gibbs.Open3.Tube
