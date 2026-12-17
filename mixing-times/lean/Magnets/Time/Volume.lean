import Magnets.Noise.Diameter
import Magnets.Time.Mode

/-! # Volume controlled by the mixing time -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

namespace Cone
variable (k : Cone d R J) (hr : RangeOn S.sites S.D R) (hj : Incident S.sites S.D J)

include hr hj in
lemma speed_limit (h : At S t) : log 2 ≤ k.rate * t := by
  obtain ⟨x,hx⟩ := S.cube.nonempty
  obtain ⟨P⟩ := Probe.exists_at S ⟨x,hx⟩
  have q := k.rate_pos
  have p := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  by_contra! g
  let u := (log 2 / k.rate + t)/2
  have a : t < log 2 / k.rate := (lt_div_iff₀ q).mpr (by linarith)
  have e : t < u := by unfold u; linarith
  have z := h.1.trans_lt e
  have m := ((h.later e.le).gap z).poincare P.obs P.centered
  have c := (Complex.re_le_norm _).trans (S.energy.form_bound P.obs (-S.sampler P.obs))
  rw [P.refl.norm,one_mul,norm_neg] at c
  have b : 6*k.W*k.K ≤ k.rate * (S.energy.form P.obs P.obs).re := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (P.mass hj) q.le)
    rw [rate,mul_assoc _ (exp J),← exp_add,add_neg_cancel,exp_zero,mul_one]
  have l := le_of_mul_le_mul_right (m.trans (c.trans ((k.cost hr hj P).trans b)))
    ((exp_pos _).trans_le (P.mass hj))
  rw [div_le_iff₀ z] at l
  have w := (div_le_iff₀ q).mpr (show log 2 ≤ u*k.rate by linarith)
  unfold u at w
  linarith

def slope := (64*k.T + |J| + 4*k.M + k.rate)/(k.a/2)

lemma slope_pos : 0 < k.slope := by
  have := k.T_pos
  have := k.M_pos
  have := k.rate_pos
  have := k.a_pos
  unfold slope; positivity

lemma room (ht : 0 ≤ t) :
    ∃ r : ℕ, (r:ℝ) ≤ k.slope*(1+t)+1 ∧
      k.T * exp (-(k.a/2)*r) * (8 * exp (4*k.M*t)) ≤ exp (-J - k.rate*t)/8 := by
  have p := k.slope_pos
  have q := k.T_pos
  have a := k.a_pos
  have v := k.M_pos
  have w := k.rate_pos
  let r := ⌈k.slope*(1+t)⌉₊
  refine ⟨r,(Nat.ceil_lt_add_one (by positivity)).le,?_⟩
  have z : (64*k.T + |J| + 4*k.M + k.rate) * (1+t) ≤ (k.a/2)*r := by
    have g := mul_le_mul_of_nonneg_left (Nat.le_ceil (k.slope*(1+t)))
      (half_pos a).le
    rwa [← mul_assoc,slope,mul_div_cancel₀ _ (half_pos a).ne'] at g
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = (64*k.T) * exp (-(k.a/2)*r + 4*k.M*t) := by rw [exp_add]; ring
    _ ≤ exp (64*k.T) * exp (-(k.a/2)*r + 4*k.M*t) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (64*k.T)]) (exp_nonneg _)
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      linarith [le_abs_self J,mul_nonneg q.le ht,mul_nonneg (abs_nonneg J) ht]

end Cone

lemma cardinal_log {r : ℕ} {B J v W M : ℝ} (w : 0 < W) {n m : ℕ} (p : 0 < n)
    (b : (n:ℝ) ≤ m * vol d (r+r)) (l : ((m:ℝ) * (exp (-J - v*t)/4))^2 ≤
      16*(W*n*exp ((8*M+1)*t))) (e : (r:ℝ) ≤ B) :
    log (n:ℝ) ≤ log 16 + log W + 2*log 4 + 2*J + (8*M+1+2*v)*t + 8*d*B := by
  have hn : (0:ℝ) < n := by positivity
  have hm : (0:ℝ) < m := pos_of_mul_pos_left (hn.trans_le b) (vol_pos _ _).le
  have i := log_le_log hn b
  have j := log_le_log (by positivity) l
  rw [log_mul hm.ne' (vol_pos _ _).ne',vol,log_pow] at i
  rw [log_pow,log_mul hm.ne' (by positivity),log_div (exp_pos _).ne' (by norm_num),log_exp,
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_mul w.ne' hn.ne'] at j
  have k := log_le_sub_one_of_pos (show (0:ℝ) < 1+2*((↑(r+r):ℝ)) by positivity)
  have g := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) d)
  push_cast at i g j
  linarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) d)]

end Magnets
