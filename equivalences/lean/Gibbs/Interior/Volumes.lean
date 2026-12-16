import Gibbs.Interior.Iteration
import Gibbs.Interior.Comparison

/-! # Volume of an enlarged observation region -/
noncomputable section
open Real Finset Filter
namespace Gibbs.Interior
open Direct
variable {d M m n r s k R α : ℕ} {a b c C D e J δ ε : ℝ} {Λ I S T : Region d}

def span (α m : ℕ) := α * m^2

lemma estimate_volume (d α : ℕ) (h : 1 ≤ m) :
    vol d (span α m) ≤ (1+2*(α:ℝ))^d * (m:ℝ)^(2*d) := by
  unfold vol span
  push_cast
  rw [pow_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  linarith [one_le_pow₀ (Nat.one_le_cast.mpr h : (1:ℝ) ≤ m) (n := 2)]

lemma enlarged (i : I ⊆ Λ) (j : I.Nonempty) (l : Small I (span α m)) :
    ((hood Λ I (4*m^2)).card : ℝ) ≤ vol d (span (α+8) m) := by
  have g := small_hood l Λ (4*m^2)
  rw [show 4*m^2 + span α m + 4*m^2 = span (α+8) m by unfold span;ring] at g
  rw [←vol_cast]
  exact Nat.cast_le.mpr (small_card g (j.mono (sub_hood i)))

lemma polynomial (d α : ℕ) (p : 0 < C) (q : 0 < c) (u : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, profile d C c m * vol d (span α m) ≤ ε := by
  have g := poly_profile d (2*d) (show 0 < C*(1+2*(α:ℝ))^d by positivity) q u
  filter_upwards [g,eventually_ge_atTop 1] with m t h
  apply (mul_le_mul_of_nonneg_left (estimate_volume d α h) (profile_pos d p _ _).le).trans
  apply le_trans _ t
  unfold profile
  exact le_of_eq (by ring)

lemma tested (d α : ℕ) (p : 0 < C) (q : 0 < c) :
    ∀ᶠ m : ℕ in atTop, profile d C c m * (1+(span α m:ℝ))^d ≤ 1/32 := by
  filter_upwards [polynomial d α p q (show (0:ℝ) < 1/32 by norm_num)] with m g
  have h := profile_pos d p c m
  refine le_trans ?_ g
  unfold vol
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) (span α m)]) _) h.le

end Gibbs.Interior
