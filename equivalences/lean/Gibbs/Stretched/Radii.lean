import Gibbs.Stretched.Sequence

/-! # Interpolating the radii without changing the stretched exponent -/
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

/-- A fixed exponent depending only on dimension. -/
def power (d : ℕ) : ℝ := Real.log 2 / Real.log (zoom d)

lemma zoom_gt (d : ℕ) : (1:ℝ) < zoom d := by
  exact_mod_cast (show 1 < zoom d by have := zoom_two d; omega)

lemma zoom_pos (d : ℕ) : 0 < zoom d := by have := zoom_two d; omega

lemma power_pos (d : ℕ) : 0 < power d :=
  div_pos (log_pos (by norm_num)) (log_pos (zoom_gt d))

lemma power_eq (d : ℕ) : (zoom d:ℝ)^power d = 2 := by
  rw [power,rpow_def_of_pos (zero_lt_one.trans (zoom_gt d)),
    mul_div_cancel₀ _ (log_pos (zoom_gt d)).ne',exp_log (by norm_num)]

lemma powers (d n : ℕ) : ((zoom d:ℝ)^n)^power d = (2:ℝ)^n := by
  rw [← rpow_natCast_mul (by positivity),mul_comm,rpow_mul_natCast (by positivity),power_eq]

lemma bracket (l : 2 ≤ L) (p : 0 < s) (k : s ≤ r) :
    ∃ n : ℕ, L^n*s ≤ r ∧ r < L^(n+1)*s := by
  have g : 1 ≤ r/s := by rw [Nat.le_div_iff_mul_le p,one_mul]; exact k
  refine ⟨Nat.log L (r/s),?_,?_⟩
  · exact (Nat.le_div_iff_mul_le p).mp (Nat.pow_log_le_self _ (by omega))
  · exact (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_pow_succ_log_self (by omega) _)

lemma stretch (d : ℕ) (p : 0 < s) {m : ℝ} (y : 0 < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ n r : ℕ, r ≤ zoom d^(n+1)*s →
      c * (r:ℝ)^power d ≤ m * (2:ℝ)^n := by
  let D := ((zoom d:ℝ)*s)^power d
  have q := zoom_pos d
  have u : 0 < D := by unfold D; positivity
  refine ⟨m/D,div_pos y u,fun n r j => ?_⟩
  rw [pow_succ,mul_assoc] at j
  have h : (r:ℝ) ≤ (zoom d:ℝ)^n * ((zoom d:ℝ)*s) := by exact_mod_cast j
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h (power_pos d).le)
    (div_pos y u).le).trans
  rw [mul_rpow (by positivity) (by positivity),powers,← mul_assoc,mul_right_comm]
  exact le_of_eq (congrArg (fun x => x*(2:ℝ)^n) (div_mul_cancel₀ m u.ne'))

end Iteration
end Gibbs
