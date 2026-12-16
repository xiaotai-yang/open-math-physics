import Gibbs.Refinement.Local

/-! # The same stretched exponent controls the truncation error -/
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
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}


variable {K : ℝ}

lemma local_poly (d a : ℕ) :
    localCost d a ≤ localCost d 0 * (1+(a:ℝ))^d := by
  rw [localCost,localCost,mul_right_comm _ (4*size d)]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (size_pos d).le)
  have k : (count d (a+2)) ≤ count d (0+2) * (1+a)^d := by
    unfold count
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by omega) d
  exact_mod_cast k

lemma between (d : ℕ) (p : 0 < s) (v : K ≤ 1) :
    ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ r : ℕ,
      2 ≤ D * exp (-c * (r:ℝ)^power d) ∨
      ∃ n : ℕ, reach d (zoom d^n*s) ≤ r ∧
        2 * localCost d 0 * rate K n ≤ D * exp (-c * (r:ℝ)^power d) := by
  have q := zoom_pos d
  obtain ⟨c,y,t⟩ := stretch d (show 0 < zoom d*s by positivity) zero_lt_one
  let D := max (2*exp 1) (2*localCost d 0)
  have l := local_pos d 0
  refine ⟨D,c,by unfold D; positivity,y,fun r => ?_⟩
  rw [neg_mul]
  by_cases k : zoom d*s ≤ r
  · right
    obtain ⟨n,l',b⟩ := bracket (zoom_two d) (by positivity) k
    rw [← mul_assoc,mul_comm _ (zoom d),mul_assoc] at l'
    refine ⟨n,l',?_⟩
    have m := t n r b.le
    rw [one_mul] at m
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*localCost d 0 ≤ D from
      le_max_right _ _) (exp_pos _).le)
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (exp_pos _).le v).trans
      (exp_le_exp.mpr (neg_le_neg m))) (by positivity)
  · left
    have w := t 0 r ((le_of_not_ge k).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    rw [pow_zero,mul_one] at w
    apply le_trans _ (mul_le_mul_of_nonneg_right (show 2*exp 1 ≤ D from le_max_left _ _)
      (exp_pos _).le)
    rw [mul_assoc,← exp_add]
    exact le_mul_of_one_le_right (by norm_num) (one_le_exp_iff.mpr (by linarith))

end Refinement
end Gibbs
