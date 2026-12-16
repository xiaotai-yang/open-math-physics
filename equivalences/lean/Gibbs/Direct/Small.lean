import Gibbs.Direct.Power

/-! # Uniform smallness with arbitrary polynomial losses -/
noncomputable section
open Real Finset Filter
namespace Gibbs
open Iteration
namespace Direct

variable {d n r s k m N M R : ℕ} {a b c e C D J ε δ : ℝ} {F : Family d}

lemma poly_profile (d n : ℕ) (p : 0 < C) (q : 0 < c) (h : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, C*(r:ℝ)^n*exp (-c*(r:ℝ)^power d) ≤ ε := by
  obtain ⟨A,k,e⟩ := absorb_power d n q
  obtain ⟨N,t⟩ := small_stretched (mul_pos p k) (half_pos q) h d
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with r u v
  rw [mul_assoc]
  have z := t r u
  rw [mul_assoc] at z
  exact (mul_le_mul_of_nonneg_left (e r v) p.le).trans z

lemma less_decay (d r : ℕ) (k : a ≤ b) :
    exp (-b*(r:ℝ)^power d) ≤ exp (-a*(r:ℝ)^power d) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg k) (by positivity))

lemma from_exp (d : ℕ) (p : 0 < b) (k : a ≤ b) (h : 1 ≤ r) :
    exp (-b*(r:ℝ)) ≤ exp (-a*(r:ℝ)^power d) :=
  (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (stretch_le d h) (neg_nonpos.mpr p.le))).trans
    (less_decay _ _ k)

lemma sqrt_profile (p : 0 < C) (d r : ℕ) (c : ℝ) :
    √(profile d C c r) = profile d (√C) (c/2) r := by
  unfold profile
  rw [sqrt_mul p.le]
  have y (x : ℝ) : √(exp x) = exp (x/2) := by
    rw [←sqrt_sq (exp_pos (x/2)).le,sq,←exp_add,add_halves]
  rw [y,show -c*(r:ℝ)^power d / 2 = -(c/2)*(r:ℝ)^power d by ring]

end Direct
end Gibbs
