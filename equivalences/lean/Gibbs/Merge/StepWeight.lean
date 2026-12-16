import Gibbs.Merge.Credit

/-! # A summable price for a polynomial displacement -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}
variable {K : Site d → Site d → ℝ} {z : Site d} {l t : List α} {u : ℝ}

def power (d k : ℕ) := k*d+2
def base (d b k : ℕ) : ℝ := (8 * (2*(b:ℝ)+1)^d * 2^power d k)⁻¹

lemma base_pos (d b k : ℕ) : 0 < base d b k := by unfold base; positivity

lemma base_le (d b k : ℕ) : base d b k ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) b; linarith)))
    (one_le_pow₀ (by norm_num))

def fraction (n : ℕ) : ℝ := (n:ℝ)⁻¹ - ((n:ℝ)+1)⁻¹

lemma fraction_ge (h : 1 ≤ n) : 1/(2*(n:ℝ)^2) ≤ fraction n := by
  have t : (1:ℝ) ≤ n := Nat.one_le_cast.mpr h
  have p : (0:ℝ) < n := by linarith
  unfold fraction
  field_simp
  linarith

lemma fraction_sum (N : ℕ) : ∑ j ∈ range N, fraction (j+1) ≤ 1 := by
  have u (n : ℕ) : ∑ j ∈ range n, fraction (j+1) = 1 - ((n:ℝ)+1)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      simp [fraction]
  rw [u]
  exact sub_le_self _ (by positivity)

lemma volume (d b k : ℕ) (o : 0 < n) :
    (↑((2*reach b k n + 1)^d):ℝ) ≤ (2*(b:ℝ)+1)^d * (n:ℝ)^(k*d) := by
  unfold reach
  push_cast
  rw [pow_mul (n:ℝ),← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith [one_le_pow₀ (Nat.one_le_cast.mpr o : (1:ℝ) ≤ n) (n := k)]

lemma payment (d b k : ℕ) (o : 0 < n) :
    2 * (↑((2*reach b k n + 1)^d):ℝ) * toll (base d b k) (power d k) n ≤ fraction n / 2 := by
  have a : 0 < (n:ℝ) := by positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (volume d b k o) zero_le_two)
    (show 0 ≤ toll (base d b k) (power d k) n by unfold toll base; positivity))
  apply le_trans _ (div_le_div_of_nonneg_right (fraction_ge o) zero_le_two)
  unfold toll base power
  rw [pow_add (n:ℝ)]
  exact le_of_eq (by field_simp; ring)


end Gibbs.Merge
