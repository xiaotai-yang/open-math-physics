import JointAreaLaws.Barrier
import JointAreaLaws.Cutoff

/-!
Scalar part of the locality argument. A path of length j ≥ n ≥ 2 can be
weighted by y^(j-n) for any y ≥ 1. Summing the resulting series, excluding
the constant and linear terms, gives (exp u - 1 - u) / y^n.
-/
noncomputable section
namespace JointAreaLaws
open Real

theorem exp_remainder (u : ℝ) (hu : 0 ≤ u) :
    exp u - 1 - u ≤ u^2 * exp u := by
  have h : exp u - 1 ≤ u * exp u := by
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
    rw [← exp_add, neg_add_cancel, exp_zero] at he
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h hu]

theorem cosh_growth (t : ℝ) :
    (exp (t/2) - 1)^2 ≤ 2 * (cosh t - 1) := by
  have h : exp (t/2)^2 = exp t := by rw [← exp_nat_mul]; norm_num; ring
  have k := add_one_le_exp (t/2)
  have l := add_one_le_exp (-t)
  rw [cosh_eq]
  nlinarith

theorem quadratic_growth (t : ℝ) (ht : 0 ≤ t) :
    t^2 * exp (t/2) ≤ 32 * (cosh t - 1) := by
  have e : exp (t/4) * exp (t/4) = exp (t/2) := by rw [← exp_add]; congr 1; ring
  have h : t/4 * exp (t/4) ≤ exp (t/2) - 1 := by
    have h' := mul_le_mul_of_nonneg_right (add_one_le_exp (t/4)) (exp_pos (t/4)).le
    linarith [add_one_le_exp (t/4)]
  have k := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq (exp _), e] at k
  linarith [cosh_growth t]

theorem cosh_large {t : ℝ} (ht : 1 ≤ t) : exp t ≤ 8 * (cosh t - 1) := by
  have p := exp_pos t
  have h : 2 ≤ exp t := by linarith [add_one_le_exp t]
  have e : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [cosh_eq]
  apply le_of_mul_le_mul_left _ p
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 * exp t - 2 by linarith)]

theorem tilted_remainder {n v t : ℝ} (_hn : 0 ≤ n) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hv₁ : v ≤ n + 1) (hv₂ : v*t ≤ n + t/2) :
    exp (-(2*n)) * (exp (v*t) - 1 - v*t) ≤ 128 * (cosh t - 1) := by
  have h : v ≤ 2 * exp (n/2) := by linarith [add_one_le_exp (n/2)]
  have hsq : v^2 ≤ 4 * exp n := by
    have he := pow_le_pow_left₀ hv h 2
    rw [mul_pow, sq (exp _), ← exp_add, add_halves] at he
    norm_num at he
    exact he
  calc
    _ ≤ exp (-(2*n)) * ((v*t)^2 * exp (v*t)) :=
      mul_le_mul_of_nonneg_left (exp_remainder _ (mul_nonneg hv ht)) (exp_pos _).le
    _ ≤ exp (-(2*n)) * (4 * exp n * t^2 * exp (n+t/2)) := by
      rw [mul_pow]
      gcongr
    _ = 4 * (t^2 * exp (t/2)) := by
      rw [show exp (-(2*n)) * (4 * exp n * t^2 * exp (n+t/2)) =
        4*t^2 * (exp (-(2*n)) * exp n * exp (n+t/2)) by ring, ← exp_add, ← exp_add,
        show -(2*n)+n+(n+t/2) = t/2 by ring]
      ring
    _ ≤ _ := by linarith [quadratic_growth t ht]

def weight (K : ℕ) (b : ℝ) := exp 2 * (1 + 1/(K*b))

theorem weight_ge_one {K : ℕ} (hk : 0 < K) {b : ℝ} (hb : 0 < b) :
    1 ≤ weight K b := by
  unfold weight
  exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by norm_num))
    (le_add_of_nonneg_right (by positivity))

theorem weight_pow {K : ℕ} (hk : 0 < K) (R r : ℕ) {b : ℝ} (hb : 0 < b) :
    ((weight K b) ^ steps R r)⁻¹ =
      exp (-cutoff K R r b) * exp (-(2*(steps R r:ℝ))) := by
  rw [weight, mul_pow, ← exp_nat_mul, ← exp_log (by positivity : 0 < 1 + 1/((K:ℝ)*b)),
    ← exp_nat_mul, ← exp_add, ← exp_neg, ← exp_add, cutoff]
  congr 1
  ring

theorem time_weight {C b t : ℝ} {K R r : ℕ} (hk : 0 < K) (hc : 0 ≤ C)
    (hk' : 2 * exp 2 * C ≤ K) (hb : 0 < b) (ht : 0 ≤ t)
    (hcut : 1 ≤ cutoff K R r b) (hle : t ≤ cutoff K R r b) :
    let u := C*b*weight K b*t
    (exp u - 1 - u) / (weight K b)^steps R r ≤
      exp (-cutoff K R r b) * (128 * (cosh t - 1)) := by
  let T := cutoff K R r b
  let v := C*b*weight K b
  have hv : 0 ≤ v := mul_nonneg (mul_nonneg hc hb.le) (zero_le_one.trans (weight_ge_one hk hb))
  have hv' : v ≤ K*b+1/2 := by
    have e : v = (2*exp 2*C) * (b + 1/K) / 2 := by
      unfold v weight
      field_simp
    rw [e]
    have h := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ b + 1/(K:ℝ))
    rw [mul_add (K:ℝ), mul_one_div_cancel (by positivity : (K:ℝ) ≠ 0)] at h
    nlinarith [show (0:ℝ) ≤ K*b by positivity]
  have hT := cutoff_time hk R r hb
  have hv₁ : v ≤ steps R r + (1:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ (K:ℝ)*b)]
  have hv₂ : v*t ≤ steps R r + t/2 := by
    linarith [mul_le_mul_of_nonneg_right hv' ht,
      mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (K:ℝ)*b)]
  dsimp only
  rw [div_eq_mul_inv, weight_pow hk R r hb, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (tilted_remainder (Nat.cast_nonneg _) hv ht hv₁ hv₂)
    (exp_pos _).le

end JointAreaLaws
