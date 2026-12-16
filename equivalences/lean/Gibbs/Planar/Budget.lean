import Gibbs.Planar.Exponential
import Gibbs.Planar.Iteration

/-! # Total additive loss over the ladder -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Planar

open Filter
variable {d R r s n j α k : ℕ} {F : Family d} {J K C c γ ε : ℝ}

lemma volume {n : ℕ} (α : ℕ) (h : 1 ≤ n) :
    ((2*(n+α*n+n)+1:ℕ):ℝ) ≤ (2*α+5 : ℝ)*n := by
  push_cast
  linarith [show (1:ℝ) ≤ n by exact_mod_cast h]

lemma budget (d α : ℕ) (p : 0 < K) (q : 0 < c) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (turns k:ℝ)*price d α K c (window k) (slack k) ≤ ε := by
  let B := 2*(α:ℝ)+5
  have y : 0 < B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop 1,coarse (d*3+1)
    (show 0 < K*B^(d*3) by positivity) q e] with k hk h
  have t : (turns k:ℝ) ≤ window k := Nat.cast_le.mpr (turns_le hk)
  have g := volume α (hk.trans (le_window k))
  have l : exp (-c*(slack k:ℝ)) ≤ exp (-c*(wide k:ℝ)) := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (by unfold slack; omega)) (by linarith)
  unfold price
  rw [Nat.cast_pow]
  apply le_trans (b := (window k:ℝ) * (K * ((B*window k)^d)^3 * exp (-c*↑(wide k))))
  · gcongr
  rw [←pow_mul,mul_pow,pow_succ (window k:ℝ) (d*3)] at *
  convert h using 1
  ring

end Gibbs.Planar
