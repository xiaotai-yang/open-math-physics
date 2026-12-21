import JointAreaLaws.Input.Choose

/-! The bit search retains the square-root and cube-root bounds for every bounded time, including the Gibbs run. -/
noncomputable section
namespace JointAreaLaws.Input
open Bits Code Finset Gibbs Matrix Real Box.Local
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

open Rates
variable {b c s ε : ℝ} {a n p q u : ℕ}

def factor (a : ℕ) (c : ℝ) := (a:ℝ)+2*c+200

theorem time_bound (p : ℕ) (z : ℝ) : |(time p z:ℝ)| ≤ |z| + tiny p := by
  have h := abs_add_le (z:ℝ) ((time p z:ℝ)-z)
  rw [add_sub_cancel] at h
  exact h.trans (add_le_add_right (read_abs _ _) _)

theorem beta_min (p : ℕ) (hb : 0 < b) : tiny p ≤ (beta p b:ℝ) := by
  rw [raised_eq]
  have hn : 0 ≤ (time p b:ℝ) := by
    unfold time readReal digit;push_cast
    exact div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (by positivity))) (by positivity)
  exact le_add_of_nonneg_left hn

theorem beta_pos (p : ℕ) (hb : 0 < b) : 0 < (beta p b:ℝ) := hb.trans_le (beta_error _ _).1

theorem beta_max (p : ℕ) (b : ℝ) : (beta p b:ℝ) ≤ b+1 :=
  (beta_error _ _).2.trans (by have he : tiny p ≤ 1 := by
                                 exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
                               linarith)

theorem fast_time (p : ℕ) (hb : 0 < b) (hs : |s| ≤ c) :
    |(time p (b*s):ℝ)| ≤ (c+1)*beta p b := by
  refine (time_bound _ _).trans ?_
  rw [abs_mul,abs_of_pos hb,add_mul,one_mul,mul_comm c]
  exact add_le_add (mul_le_mul (beta_error p b).1 hs (abs_nonneg _) (beta_pos p hb).le)
    (beta_min p hb)

theorem fast_log (hb : 0 < b) (hs : |s| ≤ c) :
    log (2+b+|b*s|) ≤ c+3+2*√b := by
  have hc := (abs_nonneg _).trans hs
  have he : 2+b+|b*s| ≤ (c+3)*(1+√b)^2 := by
    rw [abs_mul,abs_of_pos hb]
    have hx : b + b*|s| ≤ (c+3)*b := by nlinarith
    have hy := mul_le_mul_of_nonneg_left
      (show 1+b ≤ (1+√b)^2 by nlinarith [sq_sqrt hb.le,sqrt_nonneg b])
      (show 0 ≤ c+3 by linarith)
    linarith
  apply (log_le_log (by positivity) he).trans
  rw [log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos (show 0 < c+3 by linarith),
    log_le_sub_one_of_pos (show 0 < 1+√b by positivity)]

structure Growth (b x F : ℝ) : Prop where
  min : 1/2 ≤ F
  temperature : √b ≤ F
  cold : b ≤ F^2
  logarithm : x ≤ F^2
  cube : b*x ≤ F^3

theorem growth {x : ℝ} (hb : 0 < b) (hx : 1/2 ≤ x) : Growth b x (fastScale b x) := by
  have hx' : 0 < x := by linarith
  have hv : √b ≤ fastScale b x := by
    unfold fastScale;linarith [sqrt_nonneg x,show 0 ≤ (b*x)^(1/3:ℝ) by positivity]
  have hs : √x ≤ fastScale b x := by
    unfold fastScale;linarith [sqrt_nonneg b,show 0 ≤ (b*x)^(1/3:ℝ) by positivity]
  have ht : (b*x)^(1/3:ℝ) ≤ fastScale b x := le_add_of_nonneg_left (by positivity)
  refine ⟨le_trans ?_ hs,hv,(sqrt_le_iff.mp hv).2,(sqrt_le_iff.mp hs).2,?_⟩
  · nlinarith [sqrt_nonneg x,sq_sqrt hx'.le]
  have he := pow_le_pow_left₀ (by positivity) ht 3
  rwa [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/3*(↑(3:ℕ):ℝ) = 1 by norm_num,rpow_one] at he

theorem fast_precision (h : Requested a n b (b*s) ε p q) (hs : |s| ≤ c) :
    (p:ℝ) ≤ 2*accuracyScale n ε + 3*factor a c * fastScale b (accuracyScale n ε) := by
  have hg := growth h.hb h.x_min
  have hc := (abs_nonneg _).trans hs
  have ht := fast_log h.hb hs
  unfold factor
  nlinarith [h.upper,hg.min,hg.temperature,mul_le_mul_of_nonneg_left hg.min
    (show (0:ℝ) ≤ a + 2*c+7 by positivity)]

theorem Growth.ready {x F D B T : ℝ} (h : Growth b x F) (hd : 200 ≤ D)
    (hb : 0 < b) (hB : B ≤ b+1) (hp : (p:ℝ) ≤ 2*x + 3*D*F)
    (hu : 10*D*F ≤ u) : Ready true p B T u := by
  have hf : 0 < F := by linarith [h.min]
  have hd' : 0 < D := by linarith
  have hx := h.logarithm
  have h₀ : 100 ≤ (u:ℝ) := by nlinarith [h.min]
  have h₁ : (p:ℝ) ≤ 8*D*F^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show F ≤ 2*F^2 by nlinarith [h.min]) hd'.le,
      mul_le_mul_of_nonneg_right hd (sq_nonneg F)]
  have h₂ : 8*D*F^2 ≤ (u:ℝ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 2)
    rw [mul_pow (10*D)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  refine ⟨⟨⟨by exact_mod_cast h₀,by exact_mod_cast h₁.trans h₂⟩,?_⟩,?_⟩
  · apply le_trans _ h₂
    nlinarith [h.cold,h.min,mul_le_mul_of_nonneg_right hd (sq_nonneg F)]
  simp only [if_true]
  have h₃ : B*p ≤ 24*D*F^3 := by
    have he := mul_le_mul_of_nonneg_right h.cold (show 0 ≤ D*F by positivity)
    have hv := mul_le_mul_of_nonneg_left hp hb.le
    have hm : F^2 ≤ 2*F^3 := by nlinarith [mul_le_mul_of_nonneg_right h.min (sq_nonneg F)]
    linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg p : (0:ℝ)≤p),
      h.cube,mul_le_mul_of_nonneg_left hm hd'.le,mul_le_mul_of_nonneg_right hd
        (show 0 ≤ F^3 by positivity)]
  apply h₃.trans
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 3)
  rw [mul_pow (10*D)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ (show 1 ≤ 10*D by linarith) (show 2 ≤ (3:ℕ) by omega)]) (by positivity)


end JointAreaLaws.Input
