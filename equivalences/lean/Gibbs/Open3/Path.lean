import Gibbs.Open3.Interpolation

/-! # The obstruction on the path-field disk -/
noncomputable section
open Real Metric
namespace Gibbs.Open3
variable {f : ℂ → ℂ} {A L B : ℝ}

def turn : ℂ := π * Complex.I

@[simp] lemma turn_norm : ‖turn‖ = π := by
  rw [turn,norm_mul,Complex.norm_real,Real.norm_of_nonneg pi_pos.le,Complex.norm_I,mul_one]

def outerWeight : ℝ := log (4*π) / log 16

lemma outerWeight_pos : 0 < outerWeight :=
  div_pos (log_pos (by linarith [pi_gt_three])) (log_pos (by norm_num))

lemma outerWeight_lt : outerWeight < 1 :=
  (div_lt_one (log_pos (by norm_num : (1:ℝ) < 16))).mpr
    (log_lt_log (by positivity) (by linarith [pi_lt_four]))

def circle (z : ℂ) : ℂ := Complex.exp z * Complex.I / 4

lemma circle_norm (z : ℂ) : ‖circle z‖ = exp z.re / 4 := by
  rw [circle,norm_div,norm_mul,Complex.norm_exp,Complex.norm_I,mul_one]
  norm_num

lemma circle_turn : circle (log (4*π)) = turn := by
  rw [circle,← Complex.ofReal_exp,exp_log (by positivity),turn]
  push_cast
  ring

/-- The bound for the normalized analytic logarithm at the reversed phase. -/
theorem log_at_turn {R : ℝ} (pR : 4 < R) (h : 0 < L) (k : L ≤ B)
    (d : DifferentiableOn ℂ f (ball 0 R)) (e : f 0 = 0)
    (small : ∀ z ∈ ball (0 : ℂ) (1/2), (f z).re ≤ 2*L)
    (large : ∀ z ∈ ball (0 : ℂ) R, (f z).re ≤ 2*B*(R-4)) :
    ‖f turn‖ ≤ exp (log (4*L) * (1-outerWeight) + log (16*B) * outerWeight) := by
  have j : 0 < B := h.trans_le k
  have v (z : ℂ) (i : z.re ≤ log 16) : ‖circle z‖ ≤ 4 := by
    rw [circle_norm]
    linarith [(exp_le_exp.mpr i).trans_eq (exp_log (by norm_num : (0:ℝ) < 16))]
  have p : 0 < log 16 := log_pos (by norm_num)
  have a : 0 ≤ log (4*π) := log_nonneg (by linarith [pi_gt_three])
  have b : log (4*π) ≤ log 16 := log_le_log (by positivity) (by linarith [pi_lt_four])
  rw [← circle_turn]
  change ‖(f ∘ circle) (log (4*π))‖ ≤ _
  apply on_strip p a b
  · intro z _ i
    have y : circle z ∈ ball (0 : ℂ) R :=
      mem_ball_zero_iff.mpr (lt_of_le_of_lt (v z i) pR)
    exact (d.differentiableAt (isOpen_ball.mem_nhds y)).comp z
      ((Complex.differentiableAt_exp.mul_const _).div_const _)
  · intro z i
    have w : ‖circle z‖ ≤ 1/4 := by rw [circle_norm,i,exp_zero]
    have t := smaller_disk (by positivity : 0 < 2*L) (by norm_num : (0:ℝ) ≤ 1/4)
      (by norm_num : (1:ℝ)/4 < 1/2) (d.mono (ball_subset_ball (by linarith))) e small _ w
    rw [exp_log (by positivity),Function.comp_apply]
    norm_num at t
    linarith
  intro z _ i
  have u := sub_pos.mpr pR
  have t := smaller_disk (by positivity : 0 < 2*B*(R-4)) (by norm_num : (0:ℝ) ≤ 4)
    pR d e large _ (v z i)
  rw [exp_log (by positivity),Function.comp_apply]
  exact t.trans (le_of_eq (by field_simp; ring))

lemma re_bound {x y : ℂ} {a b : ℝ} (p : exp (-a) ≤ ‖x‖)
    (u : ‖x * Complex.exp y‖ ≤ exp b) : y.re ≤ b+a := by
  rw [norm_mul,Complex.norm_exp] at u
  have h := (mul_le_mul_of_nonneg_right p (exp_pos _).le).trans u
  rw [← exp_add,exp_le_exp] at h
  linarith

/-- When the growth exceeds the interpolated bound, there must be a zero. -/
theorem path_zero_radius {R D : ℝ} (pR : 4 < R) (q : D+L ≤ 2*B*(R-4))
    (h : 0 < L) (k : L ≤ B)
    (gap : L + exp (log (4*L) * (1-outerWeight) + log (16*B) * outerWeight) < A)
    (d : DifferentiableOn ℂ f (ball 0 R))
    (base : exp (-L) ≤ ‖f 0‖)
    (small : ∀ z ∈ ball (0 : ℂ) (1/2), ‖f z‖ ≤ exp L)
    (large : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ exp D)
    (far : exp A ≤ ‖f turn‖) :
    ∃ z : ℂ, ‖z‖ < R ∧ f z = 0 := by
  by_contra! n
  obtain ⟨g,e,c,t⟩ := lift_disk (by linarith) d
    (fun z i => n z (mem_ball_zero_iff.mp i))
  have a : ∀ z ∈ ball (0 : ℂ) (1/2), (g z).re ≤ 2*L := by
    intro z i
    rw [two_mul]
    apply re_bound base
    rw [← t z (ball_subset_ball (by linarith : (1:ℝ)/2 ≤ R) i)]
    exact small z i
  have b : ∀ z ∈ ball (0 : ℂ) R, (g z).re ≤ 2*B*(R-4) := by
    intro z i
    have w := large z i
    rw [t z i] at w
    linarith [re_bound base w]
  have y := (Complex.re_le_norm _).trans (log_at_turn pR h k c e a b)
  have i : turn ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by
    rw [turn_norm]
    linarith [pi_lt_four])
  rw [t turn i,norm_mul,Complex.norm_exp] at far
  have q := far.trans (mul_le_mul_of_nonneg_right
    (small 0 (mem_ball_self (by norm_num))) (exp_pos _).le)
  rw [← exp_add,exp_le_exp] at q
  linarith


theorem path_zero (h : 0 < L) (k : L ≤ B)
    (gap : L + exp (log (4*L) * (1-outerWeight) + log (16*B) * outerWeight) < A)
    (d : DifferentiableOn ℂ f (ball 0 5))
    (base : exp (-L) ≤ ‖f 0‖)
    (small : ∀ z ∈ ball (0 : ℂ) (1/2), ‖f z‖ ≤ exp L)
    (large : ∀ z ∈ ball (0 : ℂ) 5, ‖f z‖ ≤ exp B)
    (far : exp A ≤ ‖f turn‖) :
    ∃ z : ℂ, ‖z‖ < 5 ∧ f z = 0 :=
  path_zero_radius (by norm_num) (by linarith) h k gap d base small large far

end Gibbs.Open3
