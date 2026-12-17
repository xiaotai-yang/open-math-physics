import Gibbs.Open3.SheetCancellation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity

/-!
# Uniform control of the reciprocal channel

The mask norm pays for the reciprocal fugacity on matched sheets. The
condition on the mask strength can be imposed after the path fugacity
and the geometric constants have been fixed.
-/
noncomputable section
open Finset Gibbs.Dilute
namespace Gibbs.Open3.Tube
variable {α ι β : Type} [DecidableEq α] {P Y : Finset α}
  {I : Finset ι} {σ : ι → α → ℂ} {w : ι → ℂ}
  {n m k : ℕ} {q B : ℝ} {u μ : ℂ}

def budget (q B : ℝ) (k : ℕ) := q / (B / q)^k

lemma budget_pos (k : ℕ) (h : 0 < q) (p : 1 ≤ B) : 0 < budget q B k := by
  have v := zero_lt_one.trans_le p
  unfold budget
  positivity

lemma paid (h : 0 < q) (j : q ≤ 1) (p : 1 ≤ B) (l : ‖μ‖ ≤ B)
    (a : m ≤ k * n) (b : ‖u‖ ≤ budget q B k ^ n) :
    ‖μ ^ m * u‖ ≤ q ^ (n+m) := by
  have v := zero_lt_one.trans_le p
  have e : 1 ≤ B / q := (one_le_div h).mpr (j.trans p)
  have x := pow_le_pow_right₀ e a
  rw [Complex.norm_mul,Complex.norm_pow,pow_add]
  apply (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l _) b (norm_nonneg _)
    (pow_nonneg v.le _)).trans
  rw [budget,div_pow,← pow_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have t : B^m = q^m * (B / q)^m := by
    rw [← mul_pow,mul_div_cancel₀ _ h.ne']
  rw [t]
  calc
    _ = q^n * q^m * (B / q)^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem moment_paid {U : Finset β} {touch : β → Finset α}
    (h : 0 < q) (j : q ≤ 1) (p : 1 ≤ B) (l : ‖μ‖ ≤ B)
    (f : ∀ x ∈ P, x ∉ shadow U touch → ∃ g, Flip I P w σ x g)
    (v : ∀ u ∈ U, (touch u).card ≤ k) (i : Y ⊆ P) (s : U.card ≤ n)
    (a : ‖moment I w σ Y‖ ≤ budget q B k ^ n) :
    ‖μ ^ Y.card * moment I w σ Y‖ ≤ q ^ (n+Y.card) := by
  by_cases e : moment I w σ Y = 0
  · rw [e,mul_zero,norm_zero]
    exact pow_nonneg h.le _
  exact paid h j p l ((matched_card f v i e).trans (Nat.mul_le_mul_left _ s)) a

omit [DecidableEq α] in
lemma norm_word (s : α → ℂ) (Y : Finset α) (h : ∀ i ∈ Y, ‖s i‖ = 1) :
    ‖word Y s‖ = 1 := by
  rw [word,Complex.norm_prod]
  exact prod_eq_one h

omit [DecidableEq α] in
lemma norm_moment (h : ∀ i ∈ I, ∀ x ∈ Y, ‖σ i x‖ = 1)
    (p : ∑ i ∈ I, ‖w i‖ ≤ B) : ‖moment I w σ Y‖ ≤ B := by
  apply (norm_sum_le ..).trans
  apply le_trans _ p
  exact sum_le_sum fun i j => by rw [Complex.norm_mul,norm_word _ _ (h _ j),mul_one]

end Gibbs.Open3.Tube
