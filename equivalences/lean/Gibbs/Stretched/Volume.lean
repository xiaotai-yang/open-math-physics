import Gibbs.Stretched.Criterion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Polynomial numbers of test sites cost only half the stretched rate -/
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

open Filter
variable {C c : ℝ}

lemma absorb_aspect (p : 0 < C) (q : 0 < c) (d a : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, 0 < n → n ≤ (2*(a*r)+1)^d →
      sqrt n * (C * exp (-c * (r:ℝ)^power d)) ≤ D * exp (-(c/2) * (r:ℝ)^power d) := by
  obtain ⟨k,u⟩ := exists_nat_gt (1/power d)
  obtain ⟨A,h,z⟩ := poly_exp (k*d) (show (0:ℝ) ≤ 1 by norm_num) q
  refine ⟨(1+2*(a:ℝ))^d * C * A,by positivity,fun r j n l y => ?_⟩
  have b : (1:ℝ) ≤ r := Nat.one_le_cast.mpr j
  let t := (r:ℝ)^power d
  have w : 0 ≤ t := by unfold t; positivity
  have m : (r:ℝ) ≤ (1+t)^k := by
    have f : 1 ≤ power d * (k:ℝ) := by
      rw [mul_comm]
      exact ((div_lt_iff₀ (power_pos d)).mp u).le
    have a := rpow_le_rpow_of_exponent_le b f
    rw [rpow_one,rpow_mul_natCast (by positivity)] at a
    exact a.trans (pow_le_pow_left₀ w (le_add_of_nonneg_left zero_le_one) k)
  have a₀ : (2:ℝ)*(a*r)+1 ≤ (1+2*(a:ℝ))*(1+t)^k := by
    nlinarith [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg a)]
  have e : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr l
  have f := (sqrt_le_iff.mpr ⟨Nat.cast_nonneg n,by nlinarith [sq_nonneg ((n:ℝ)-1)]⟩ :
    sqrt n ≤ (n:ℝ))
  have g : (n:ℝ) ≤ ((2:ℝ)*(a*r)+1)^d := by exact_mod_cast y
  have o := f.trans (g.trans (pow_le_pow_left₀ (by positivity) a₀ d))
  rw [mul_pow,← pow_mul] at o
  have a' := z t w
  rw [one_mul] at a'
  apply (mul_le_mul_of_nonneg_right o (show 0 ≤ C*exp (-c*t) by positivity)).trans
  rw [mul_assoc ((1+2*(a:ℝ))^d * C)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a' (by positivity))
  exact le_of_eq (by ring)

lemma small_stretched (p : 0 < C) (q : 0 < c) (v : 0 < ε) (d : ℕ) :
    ∃ N : ℕ, ∀ r ≥ N, C * exp (-c * (r:ℝ)^power d) ≤ ε := by
  have t : Tendsto (fun r : ℕ => (r:ℝ)^power d) atTop atTop :=
    (tendsto_rpow_atTop (power_pos d)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N,b⟩ := eventually_atTop.mp (tendsto_atTop.mp t ((Real.log C - Real.log ε)/c))
  refine ⟨N,fun r i => ?_⟩
  rw [← log_le_log_iff (by positivity) v,log_mul p.ne' (exp_pos _).ne', log_exp]
  have a := (div_le_iff₀ q).mp (b r i)
  linarith

end Iteration
end Gibbs
