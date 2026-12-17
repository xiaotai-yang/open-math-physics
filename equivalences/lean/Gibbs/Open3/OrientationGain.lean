import Gibbs.Open3.Path
import Gibbs.Open3.LogDecay

/-! # The real pressure difference of the two channels -/
noncomputable section
open Real Metric
namespace Gibbs.Open3.Tube
variable {r R m a : ℝ} {z u v t x y A B : ℂ} {n : ℕ}

def contrast (z : ℂ) := log ‖1-z‖ - log ‖1+z‖
def relative (μ : ℂ) (n : ℕ) (v : ℂ) := μ^n * Complex.exp v

lemma away_plus (h : ‖z‖ ≤ 1/2) : 0 < ‖1+z‖ := by
  have l := norm_sub_norm_le (1:ℂ) (-z)
  rw [norm_one,norm_neg,sub_neg_eq_add] at l
  linarith

lemma away_minus (h : ‖z‖ ≤ 1/2) : 0 < ‖1-z‖ := by
  have l := norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at l
  linarith

lemma contrast_of (h : ‖z‖ ≤ 1/2) (i : 0 ≤ z.re) : contrast z ≤ 0 := by
  apply sub_nonpos.mpr
  apply log_le_log (away_minus h)
  have p : ‖1-z‖^2 ≤ ‖1+z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub,
      one_mul,Complex.conj_re]
    linarith
  exact le_of_sq_le_sq p (norm_nonneg _)

lemma log_norm_bound (h : ‖z‖ ≤ 1/2) : |log ‖1+z‖| ≤ 3/2*‖z‖ :=
  (Complex.log_re _ ▸ Complex.abs_re_le_norm _ : |log ‖1+z‖| ≤ ‖Complex.log (1+z)‖).trans
    (Complex.norm_log_one_add_half_le_self h)

lemma contrast_bound (h : ‖z‖ ≤ 1/2) : |contrast z| ≤ 3*‖z‖ := by
  have k := log_norm_bound (z := -z) (by rwa [norm_neg])
  rw [norm_neg,← sub_eq_add_neg] at k
  exact (abs_sub ..).trans ((add_le_add k (log_norm_bound h)).trans_eq (by ring))

lemma contrast_gain (p : 0 ≤ r) (q : r ≤ 1) (h : ‖z‖ ≤ 1/2)
    (e : ‖z + r‖ ≤ r/2) : r/2 ≤ contrast z := by
  have a := (Complex.abs_re_le_norm _).trans e
  rw [Complex.add_re,Complex.ofReal_re] at a
  have b := Complex.re_le_norm (1-z)
  rw [Complex.sub_re,Complex.one_re] at b
  have y : 1 ≤ ‖1-z‖ := by linarith [(abs_le.mp a).2]
  have u : ‖1+z‖ ≤ 1-r/2 := by
    rw [show 1+z = ((1-r:ℝ):ℂ) + (z+r) by push_cast;ring]
    apply (norm_add_le ..).trans
    rw [Complex.norm_of_nonneg (sub_nonneg.mpr q)]
    linarith
  unfold contrast
  linarith [log_nonneg y, log_le_sub_one_of_pos (away_plus h)]

lemma log_pair (k : t ≠ 0) (q : u ≠ 0) (h : ‖z‖ ≤ 1/2)
    (p : t * x = u * (1 + z)) (n : t * y = u * (1 - z)) :
    log ‖y‖ - log ‖x‖ = contrast z := by
  have a := congrArg norm p
  have b := congrArg norm n
  rw [norm_mul,norm_mul] at a b
  rw [show ‖x‖ = ‖u‖ * ‖1+z‖ / ‖t‖ from (eq_div_iff (norm_ne_zero_iff.mpr k)).mpr
    ((mul_comm ..).trans a),
    show ‖y‖ = ‖u‖ * ‖1-z‖ / ‖t‖ from (eq_div_iff (norm_ne_zero_iff.mpr k)).mpr
    ((mul_comm ..).trans b)]
  have m := norm_ne_zero_iff.mpr q
  have l := norm_ne_zero_iff.mpr k
  rw [log_div (mul_ne_zero m (away_minus h).ne') l,log_div (mul_ne_zero m (away_plus h).ne') l,
    log_mul m (away_minus h).ne',log_mul m (away_plus h).ne',contrast]
  ring

lemma ratio_eq (k : t ≠ 0) (p : t*x = A + u^n*B) (q : t*y = A - u^n*B)
    (a : Complex.exp v = A) (b : Complex.exp z = B) (h : ‖relative u n (z-v)‖ ≤ 1/2) :
    log ‖y‖ - log ‖x‖ = contrast (relative u n (z-v)) := by
  subst A B
  apply log_pair k (Complex.exp_ne_zero v) h
  · rw [p,relative,Complex.exp_sub,mul_add,mul_one,mul_left_comm,
      mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  rw [q,relative,Complex.exp_sub,mul_sub,mul_one,mul_left_comm,
    mul_div_cancel₀ _ (Complex.exp_ne_zero _)]

end Gibbs.Open3.Tube
