import Gibbs.Open3.Fugacity

/-! # Rotating the tube ratio at imaginary path parameter π -/
noncomputable section
open Real Metric
namespace Gibbs.Open3.Tube
variable {r R m a : ℝ} {z u v t x y A B : ℂ} {n : ℕ}

variable {f : ℂ → ℂ}
structure Slender (n : ℕ) (f : ℂ → ℂ) : Prop where
  regular : ∀ z : ℂ, ‖z‖ < 1 → DifferentiableAt ℂ f z
  bound : ∀ z : ℂ, ‖z‖ < 1 → ‖f z‖ ≤ n/100
  real : (f 0).im = 0

def rotated (a : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  relative (fugacity a (z/n)) n (f (z/n))

lemma scaled (k : 6 ≤ n) (e : ‖z‖ ≤ 5) : ‖z/n‖ < 1 := by
  rw [norm_div,Complex.norm_natCast,div_lt_iff₀ (by positivity),one_mul]
  exact e.trans_lt (by exact_mod_cast (show 5 < n by omega))

lemma Slender.at_zero (h : Slender n f) : ‖f 0‖ ≤ n/100 :=
  h.bound _ (by simp)

lemma Slender.move (h : Slender n f) (k : 6 ≤ n) (e : ‖z‖ ≤ 5) :
    ‖f (z/n) - f 0‖ ≤ ‖z‖/50 := by
  have p : 0 < (n:ℝ) := by positivity
  have v : DifferentiableOn ℂ f (ball 0 1) :=
    fun _ j => (h.regular _ (mem_ball_zero_iff.mp j)).differentiableWithinAt
  have b : Set.MapsTo f (ball 0 1) (closedBall (f 0) (n/50)) := by
    intro w i
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith [h.bound w (mem_ball_zero_iff.mp i),h.at_zero])
  have l := Complex.dist_le_div_mul_dist_of_mapsTo_ball v b
    (mem_ball_zero_iff.mpr (scaled k e))
  rw [dist_eq_norm,dist_zero_right,norm_div,Complex.norm_natCast] at l
  apply l.trans_eq
  field_simp

lemma Slender.write (h : Slender n f) (k : 6 ≤ n) (a : ℝ) (z : ℂ) :
    rotated a n f z =
      (initial a n (f 0) : ℂ) * Complex.exp (z + (f (z/n) - f 0)) := by
  have p : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← initial_eq a n h.real,rotated,relative,relative,fugacity,mul_pow,
    ← Complex.exp_nat_mul,mul_div_cancel₀ _ p,mul_assoc,mul_assoc,
    ← Complex.exp_add,← Complex.exp_add]
  congr 2
  ring

lemma Slender.size (h : Slender n f) (k : 6 ≤ n) (a : ℝ) (e : ‖z‖ ≤ 5) :
    ‖rotated a n f z‖ ≤ initial a n (f 0) * exp 6 := by
  rw [h.write k,norm_mul,Complex.norm_of_nonneg (initial_pos ..).le,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (initial_pos ..).le
  apply exp_le_exp.mpr
  exact (Complex.re_le_norm _).trans ((norm_add_le ..).trans (by linarith [h.move k e]))

lemma Slender.half (h : Slender n f) (k : 6 ≤ n) (i : 10 ≤ a) (e : ‖z‖ ≤ 5) :
    ‖rotated a n f z‖ ≤ 1/2 :=
  (h.size k a e).trans (initial_small i (by omega) h.at_zero)

lemma Slender.upper (h : Slender n f) (k : 6 ≤ n) (i : 10 ≤ a) (e : ‖z‖ ≤ 5) :
    |contrast (rotated a n f z)| ≤ 3 * exp 6 * initial a n (f 0) := by
  apply (contrast_bound (h.half k i e)).trans
  exact (mul_le_mul_of_nonneg_left (h.size k a e) (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

lemma Slender.small (h : Slender n f) (k : 6 ≤ n) (i : 10 ≤ a) (e : ‖z‖ ≤ 1/2) :
    contrast (rotated a n f z) ≤ 0 := by
  have w := e.trans (by norm_num : (1:ℝ)/2 ≤ 5)
  apply contrast_of (h.half k i w)
  rw [h.write k,Complex.re_ofReal_mul,Complex.exp_re]
  apply mul_nonneg (initial_pos ..).le
  apply mul_nonneg (exp_pos _).le
  have b := (Complex.abs_im_le_norm _).trans (norm_add_le z (f (z/n)-f 0))
  exact cos_nonneg_of_mem_Icc (by
    rw [Set.mem_Icc]
    constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2,h.move k w,pi_gt_three])

lemma turn_le : ‖turn‖ ≤ 5 := by rw [turn_norm]; linarith [pi_lt_four]

lemma Slender.gain (h : Slender n f) (k : 6 ≤ n) (i : 10 ≤ a) :
    initial a n (f 0) / 2 ≤ contrast (rotated a n f turn) := by
  have p := (initial_pos a n (f 0)).le
  apply contrast_gain p ((initial_le i (by omega) h.at_zero).trans (by norm_num))
    (h.half k i turn_le)
  let w := f (turn/n) - f 0
  have l : ‖w‖ ≤ 1/4 := (h.move k turn_le).trans (by linarith [turn_le])
  have d := Complex.norm_exp_sub_one_le (l.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have e : Complex.exp turn = -1 := Complex.exp_pi_mul_I
  rw [h.write k,Complex.exp_add,e]
  change ‖(initial a n (f 0) : ℂ) * (-1 * Complex.exp w) + initial a n (f 0)‖ ≤ _
  rw [show ∀ x : ℂ, x * (-1 * Complex.exp w) + x = -x * (Complex.exp w - 1)
    from fun x => by ring,norm_mul,norm_neg,Complex.norm_of_nonneg p]
  exact (mul_le_mul_of_nonneg_left (by linarith : ‖Complex.exp w - 1‖ ≤ 1/2) p).trans_eq
    (by ring)

end Gibbs.Open3.Tube
