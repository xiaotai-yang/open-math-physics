import Gibbs.Open3.Plan

/-! # A common exponential rate for both scales -/
noncomputable section
open Finset Real Gibbs.Polymer
namespace Gibbs.Open3
variable {d K r : ℕ} {X Y : Region d}

def decay (K : ℕ) := min (speed K) (spanRate 50 480 / 8)
def prefactor (K : ℕ) := 12 * exp 3 ^ 2 * exp (decay K * 50)

lemma decay_pos (K : ℕ) : 0 < decay K :=
  lt_min (speed_pos _) (div_pos (rate_pos ..) (by norm_num))

lemma prefactor_pos (K : ℕ) : 0 < prefactor K := by unfold prefactor; positivity

lemma size_one (h : X.Nonempty) : 1 ≤ (X.card : ℝ) := by
  exact_mod_cast card_pos.mpr h

lemma prefactor_near (x : X.Nonempty) (y : Y.Nonempty) (i : r ≤ 50) (K : ℕ) :
    2 ≤ prefactor K * X.card * Y.card * exp (-decay K*r) := by
  have a : 1 ≤ exp (decay K*50) * exp (-decay K*r) := by
    rw [← exp_add,neg_mul,← sub_eq_add_neg,← mul_sub]
    exact one_le_exp (mul_nonneg (decay_pos _).le (sub_nonneg.mpr (by exact_mod_cast i)))
  have b := mul_le_mul (size_one x) (size_one y) zero_le_one (Nat.cast_nonneg _)
  have c : 1 ≤ exp 3 ^ 2 := one_le_pow₀ (one_le_exp (by norm_num))
  rw [prefactor]
  calc
    2 ≤ 12 * exp 3 ^ 2 := by linarith
    _ ≤ 12 * exp 3 ^ 2 * (X.card * (Y.card : ℝ)) * (exp (decay K*50) * exp (-decay K*r)) :=
      (le_mul_of_one_le_right (by positivity) (by simpa only [one_mul] using b)).trans
        (le_mul_of_one_le_right (by positivity) a)
    _ = _ := by ring

theorem prefactor_far (x : X.Nonempty) (y : Y.Nonempty) (i : 50 ≤ r) (K : ℕ) :
    (2*X.card*exp (-spanRate 50 480*r) +
      2*(2*X.card*exp (-spanRate 50 480*(↑(r/4 : ℕ))) +
         2*Y.card*exp (-spanRate 50 480*(↑(r/4 : ℕ)))) +
      2*exp (-(speed K*r))) * exp 3 ^ 2 ≤
      prefactor K * X.card * Y.card * exp (-decay K*r) := by
  let E := exp (-decay K*r)
  have he : 0 ≤ E := (exp_pos _).le
  have a : exp (-spanRate 50 480*r) ≤ E := by
    apply exp_le_exp.mpr
    have h := (min_le_right (speed K) (spanRate 50 480/8))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (h.trans (by linarith [rate_pos 50 480])))
      (Nat.cast_nonneg _)
  have b : exp (-spanRate 50 480*(↑(r/4 : ℕ))) ≤ E := by
    apply exp_le_exp.mpr
    rw [neg_mul,neg_mul,neg_le_neg_iff]
    have j : (r:ℝ) ≤ 8*(↑(r/4 : ℕ)) := by exact_mod_cast (show r ≤ 8*(r/4) by omega)
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg r)).trans
    linarith [mul_le_mul_of_nonneg_left j (rate_pos 50 480).le]
  have c : exp (-(speed K*r)) ≤ E := by
    apply exp_le_exp.mpr
    rw [neg_mul,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have ax : (X.card : ℝ) ≤ X.card * (Y.card : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (size_one y)
  have ay : (Y.card : ℝ) ≤ X.card * (Y.card : ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (size_one x)
  have az := (size_one x).trans ax
  calc
    _ ≤ (2*(X.card * (Y.card:ℝ))*E +
          2*(2*(X.card * (Y.card:ℝ))*E + 2*(X.card * (Y.card:ℝ))*E) +
          2*(X.card * (Y.card:ℝ))*E) * exp 3 ^ 2 := by
      have ac : 2 * exp (-(speed K*r)) ≤ 2*(X.card * (Y.card:ℝ))*E :=
        mul_le_mul (le_mul_of_one_le_right (by norm_num) az) c (exp_pos _).le (by positivity)
      gcongr
    _ = 12 * exp 3 ^ 2 * X.card * Y.card * E := by ring
    _ ≤ _ := by
      have k : 12 * exp 3 ^ 2 ≤ prefactor K :=
        le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg (decay_pos K).le (by norm_num)))
      change _ ≤ _ * E
      gcongr

end Gibbs.Open3
