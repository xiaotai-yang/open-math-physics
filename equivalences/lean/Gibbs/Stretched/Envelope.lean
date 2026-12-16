import Gibbs.Stretched.Step

/-! # Turn the geometric recurrence into a bound at every integer radius -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Scale
namespace Iteration
variable {d R a k r s n M z L : ℕ} {Λ I S Q T X Y : Region d}
variable {H : Sample d} {F : Family d} {δ ε ζ J : ℝ} {i : I ⊆ H.sites}

variable {C m c K : ℝ}

/-- The same envelope controls the squared error and the additive remainder. -/
lemma envelope (d n : ℕ) (p : 0 < s) (u : 0 < K) (v : K ≤ 1)
    (x : 0 < c) (b : m ≤ 1) (j : m ≤ c)
    {t : ℝ} (a : t ≤ m * (2:ℝ)^n) :
    rate K n ^ 2 + exp (-c*((zoom d^n*s : ℕ):ℝ)) ≤ 2 * exp (-t) := by
  have l : (2:ℝ)^n ≤ ((zoom d^n*s : ℕ):ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (zoom_two d) n).trans (Nat.le_mul_of_pos_right _ p)
  rw [two_mul]
  apply add_le_add
  · have q := a.trans (mul_le_of_le_one_left (by positivity) b)
    have y := (pow_le_pow_of_le_one (rate_pos u n).le (rate_le u v n)
      (show 1 ≤ (2:ℕ) by norm_num))
    rw [pow_one] at y
    exact y.trans ((mul_le_of_le_one_left (exp_pos _).le v).trans
      (exp_le_exp.mpr (neg_le_neg q)))
  · rw [neg_mul]
    exact exp_le_exp.mpr (neg_le_neg (a.trans (mul_le_mul j l (by positivity) x.le)))

lemma uniform_envelope (d : ℕ) (p : 0 < s) (u : 0 < K) (v : K ≤ 1)
    (h : 0 < C) (x : 0 < c) :
    ∃ D a : ℝ, 0 < D ∧ 0 < a ∧ ∀ r : ℕ,
      2 ≤ D * exp (-a * (r:ℝ)^power d) ∨
      ∃ n : ℕ, zoom d*(zoom d^n*s) ≤ r ∧
        C*(rate K n ^ 2 + exp (-c*((zoom d^n*s : ℕ):ℝ))) ≤ D * exp (-a * (r:ℝ)^power d) := by
  let m := min 1 c
  have z : 0 < m := lt_min zero_lt_one x
  have q := zoom_pos d
  obtain ⟨a,y,t⟩ := stretch d (show 0 < zoom d*s by positivity) z
  let D := max (2*exp m) (C*2)
  refine ⟨D,a,by unfold D; positivity,y,fun r => ?_⟩
  rw [neg_mul]
  by_cases k : zoom d*s ≤ r
  · right
    obtain ⟨n,l,b⟩ := bracket (zoom_two d) (by positivity) k
    rw [← mul_assoc,mul_comm _ (zoom d),mul_assoc] at l
    refine ⟨n,l,?_⟩
    have e := envelope d n p u v x (min_le_left _ _) (min_le_right _ _) (t n r b.le)
    apply (mul_le_mul_of_nonneg_left e h.le).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  · left
    have w := t 0 r ((le_of_not_ge k).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [pow_zero,mul_one] at w
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*exp m ≤ D from le_max_left _ _)
      (exp_pos _).le)
    rw [mul_assoc,← exp_add]
    exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by linarith))

end Iteration
end Gibbs
