import Gibbs.Direct.Compensation

/-! # An eventually uniform stretched exponential envelope for the tail -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma tail_eventually (d : ℕ) (p : 0 < C) (u : 0 < e) (q : 0 < a)
    (i : 3*a ≤ c) (j : 3*a ≤ e) :
    ∀ᶠ r : ℕ in atTop, ∀ B : ℝ, 0 ≤ B → B ≤ exp (a*(r:ℝ)^power d) →
      tail d C c B e r ≤ exp (-a*(r:ℝ)^power d) := by
  have x := poly_profile d d (show 0 < 3*C*5^d by positivity) q (show (0:ℝ)<1/2 by norm_num)
  have y := poly_profile d 0 (show 0 < C+1 by positivity) q (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [x,y,eventually_ge_atTop 1] with r h k t
  intro B l m
  have n : 1 ≤ exp (a*(r:ℝ)^power d) := one_le_exp_iff.mpr (by positivity)
  have g : exp (-a*(r:ℝ)^power d)*exp (a*(r:ℝ)^power d) = 1 := by
    rw [←exp_add,neg_mul,neg_add_cancel,exp_zero]
  have v : (1+((4*r:ℕ):ℝ))^d ≤ (5*(r:ℝ))^d := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [(Nat.one_le_cast.mpr t : (1:ℝ) ≤ r)]) d
  refine pay p (exp_pos _) n g (profile_pos d p c r).le
    (mul_le_mul_of_nonneg_left (cube_decay i d r) p.le)
    ((from_exp d u le_rfl t).trans (cube_decay j d r)) (by positivity) v l m ?_ ?_ (exp_pos _).le
  · rw [mul_pow,←mul_assoc]
    exact h
  · rwa [pow_zero,mul_one] at k

end Direct
end Gibbs
