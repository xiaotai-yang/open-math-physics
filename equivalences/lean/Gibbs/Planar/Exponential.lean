import Gibbs.Planar.Scales

/-! # Coarse block errors dominate polynomial volume factors -/
noncomputable section
open Real
namespace Gibbs.Planar

open Filter
variable {d R r s n j α k : ℕ} {J K C c γ ε : ℝ}

lemma large (C : ℝ) : ∀ᶠ k : ℕ in atTop, C ≤ (k:ℝ) := by
  obtain ⟨m,h⟩ := exists_nat_gt C
  exact eventually_atTop.mpr ⟨m,fun _ e => h.le.trans (Nat.cast_le.mpr e)⟩

lemma small_exp (p : 0 < C) (q : 0 < c) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * exp (-c*k) ≤ ε :=
  eventually_atTop.mpr (exp_eventually_small p q e)

lemma cubic (D : ℝ) (q : 0 < c) :
    ∀ᶠ k : ℕ in atTop, D*(k:ℝ)^2 - c*↑(wide k) ≤ -(k:ℝ) := by
  filter_upwards [large ((D+1)/c),large 1] with k h a
  have m := (div_le_iff₀ q).mp h
  unfold wide
  rw [Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_right m (sq_nonneg (k:ℝ)),
    show (k:ℝ) ≤ (k:ℝ)^2 by nlinarith]

lemma coarse (m : ℕ) (p : 0 < C) (q : 0 < c) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * (window k:ℝ)^m * exp (-c * ↑(wide k)) ≤ ε := by
  filter_upwards [cubic ((m:ℝ)*4) q,
    small_exp (show 0 < C*80000^m by positivity) zero_lt_one e] with k h g
  calc
    _ ≤ C * (80000*exp (4*(k:ℝ)^2))^m * exp (-c*↑(wide k)) := by
      gcongr
      exact window_upper k
    _ ≤ ε := by
      rw [mul_pow, ←exp_nat_mul, ←mul_assoc C, mul_assoc,←exp_add]
      apply le_trans _ g
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

lemma fine (m : ℕ) (p : 0 < C) (q : 0 < c) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, C * (wide k:ℝ)^m * exp (-c*k) ≤ ε := by
  obtain ⟨D,u,v⟩ := poly_exp (3*m) zero_le_one q
  filter_upwards [small_exp (mul_pos p u) (half_pos q) e] with k h
  unfold wide
  rw [Nat.cast_pow,←pow_mul,mul_assoc]
  rw [mul_assoc] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ p.le
  apply le_trans _ (v k (Nat.cast_nonneg _))
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _

end Gibbs.Planar
