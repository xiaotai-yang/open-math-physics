import JointAreaLaws.Input.Fast

/-! Real-time control of the input scale. The clock variable is Jt and is rounded independently of the inverse temperature. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {a n p q u : ℕ} {b ε s : ℝ}

def whole (b s x : ℝ) := timeScale b s + x

theorem timeScale_eq (hb : 0 < b) (s : ℝ) :
    √(1+b)*timeScale b s = 1+b+|b*s| := by
  have ht : 0 < √(1+b) := by positivity
  rw [timeScale,mul_add,← sq,sq_sqrt (by positivity),mul_div_cancel₀ _ ht.ne',
    abs_mul,abs_of_pos hb]

theorem timeScale_le (hb : 0 < b) (s : ℝ) : √(1+b) ≤ timeScale b s :=
  le_add_of_nonneg_right (by positivity)

theorem whole_min (h : Requested a n b (b*s) ε p q) :
    1 ≤ whole b s (accuracyScale n ε) := by
  have ht : 1 ≤ √(1+b) := Real.one_le_sqrt.mpr (by linarith [h.hb])
  exact ht.trans ((timeScale_le h.hb s).trans (le_add_of_nonneg_right (by linarith [h.x_min])))

theorem long_log (hb : 0 < b) (s : ℝ) :
    log (2+b+|b*s|) ≤ 2*timeScale b s := by
  have ht : 1 ≤ timeScale b s := (Real.one_le_sqrt.mpr (by linarith : 1 ≤ 1+b)).trans
    (timeScale_le hb s)
  have he : 2+b+|b*s| ≤ 2*timeScale b s^2 := by
    nlinarith [timeScale_eq hb s,mul_le_mul_of_nonneg_right (timeScale_le hb s) (by linarith :
      0 ≤ timeScale b s)]
  apply (log_le_log (by positivity) he).trans
  rw [log_mul (by norm_num) (pow_ne_zero _ (by linarith)),log_pow]
  push_cast
  linarith [log_two_upper,log_le_sub_one_of_pos (show 0 < timeScale b s by linarith)]

theorem long_precision (h : Requested a n b (b*s) ε p q) :
    (p:ℝ) ≤ factor a 0 * whole b s (accuracyScale n ε) := by
  have ht := mul_le_mul_of_nonneg_left (whole_min h) (Nat.cast_nonneg (α := ℝ) a)
  have he := whole_min h
  unfold factor whole at *
  linarith [long_log h.hb s,h.upper,h.x_min]

theorem time_quadratic (h : Requested a n b (b*s) ε p q) :
    (time p (b*s):ℝ)^2 ≤ (1+beta p b)*(whole b s (accuracyScale n ε))^2 := by
  have hb := h.hb
  let W := whole b s (accuracyScale n ε)
  have hw : 1 ≤ W := whole_min h
  have hx : tiny p ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ht : |(time p (b*s):ℝ)| ≤ √(1+b)*W := by
    apply (time_bound _ _).trans
    unfold W whole
    rw [mul_add,timeScale_eq hb]
    linarith [mul_nonneg (sqrt_nonneg (1+b)) (show 0 ≤ accuracyScale n ε by linarith [h.x_min])]
  have he := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by linarith [(beta_error p b).1]) (sq_nonneg _))

theorem long_ready (h : Requested a n b (b*s) ε p q)
    (hu : 10*factor a 0*whole b s (accuracyScale n ε) ≤ u) :
    Ready false p (beta p b) (time p (b*s)) u := by
  let W := whole b s (accuracyScale n ε)
  have hw : 1 ≤ W := whole_min h
  have hd : 200 ≤ factor a 0 := by unfold factor;linarith [Nat.cast_nonneg (α := ℝ) a]
  have ht : 2*W ≤ (u:ℝ) := le_trans (mul_le_mul_of_nonneg_right
    (by linarith : 2 ≤ 10*factor a 0) (by linarith : 0 ≤ W)) hu
  have hs : (100:ℝ) ≤ u := by
    apply le_trans _ hu
    nlinarith [whole_min h]
  have hp : (p:ℝ) ≤ u := (long_precision h).trans
    ((mul_le_mul_of_nonneg_right (by linarith : factor a 0 ≤ 10*factor a 0)
      (by linarith : 0 ≤ W)).trans hu)
  have hv : 2*W^2 ≤ (u:ℝ)^2 := by nlinarith
  refine ⟨⟨⟨by exact_mod_cast hs,by exact_mod_cast (show (p:ℝ) ≤ (u:ℝ)^2 by nlinarith)⟩,?_⟩,
    ?_⟩
  · have he : √(1+b) ≤ W := (timeScale_le h.hb s).trans
      (le_add_of_nonneg_right (by linarith [h.x_min]))
    linarith [(sqrt_le_iff.mp he).2,beta_max p b,sq_nonneg W]
  simp only [Bool.false_eq_true,if_false]
  refine ⟨by exact_mod_cast hp,?_⟩
  have he := time_quadratic h
  have h₀ := beta_pos p h.hb
  change (time p (b*s):ℝ)^2 ≤ (1+beta p b)*W^2 at he
  linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+(beta p b:ℝ) by linarith)]


end JointAreaLaws.Input
