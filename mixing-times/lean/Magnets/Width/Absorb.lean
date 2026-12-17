import Magnets.Width.Scales

/-! # Absorbing the logarithmic prefactors into the target time scale -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

variable {I W : Region d} {F : Finset (Edge d)} {b B : ℝ}

variable {w : Coupling d} {h m C : ℝ}
variable {L N : ℝ}

open Islands
variable {q a v : ℝ}

lemma quadratic_exp (a : ℝ) (k : 0 ≤ a) : a^2 ≤ exp (2*a) := by
  have u : a ≤ exp a := by linarith [add_one_le_exp a]
  rw [two_mul,exp_add,sq]
  exact mul_le_mul u u k (exp_nonneg _)

lemma log_volume (u : 1 ≤ N) (p : 1 ≤ a) (e : log N ≤ exp (2*a)) :
    log (128*(N+1)) ≤ 257*exp (2*a) := by
  have k := zero_lt_one.trans_le u
  have v : 1 ≤ exp (2*a) := one_le_exp (by linarith)
  calc
    _ ≤ log (256*N) := log_le_log (by positivity) (by linarith)
    _ = log 256 + log N := log_mul (by norm_num) k.ne'
    _ ≤ _ := by linarith [log_le_self (by norm_num : (0:ℝ) ≤ 256)]

def overheadCost (C q m v : ℝ) :=
  (growth q * m + 257 + 2) + C*(m+5+v)

lemma overhead_pos (k : 0 ≤ C) (l : 0 ≤ q) (u : 0 ≤ m) (w : 0 ≤ v) :
    0 < overheadCost C q m v := by
  have h := growth_pos l
  unfold overheadCost
  positivity

lemma absorb (k : 0 ≤ C) (l : 0 ≤ q) (u : 0 ≤ m) (_w : 0 ≤ v)
    (r : 1 ≤ N) (p : 1 ≤ a) (e : log N ≤ exp (2*a))
    (b₀ : 0 ≤ b) (n : b ≤ m * exp (2*a)) :
    runTime C q b (v*a) N ≤ exp (overheadCost C q m v * a) := by
  let D := growth q * m + 257
  have z := growth_pos l
  have d : 0 ≤ D := by unfold D;positivity
  have g : budget q b N ≤ exp ((D+2)*a) := by
    have y := add_le_add (mul_le_mul_of_nonneg_left n z.le) (log_volume r p e)
    have t : D ≤ exp (D*a) := by linarith [le_mul_of_one_le_right d p,add_one_le_exp (D*a)]
    rw [add_mul,exp_add]
    exact y.trans (le_trans (le_of_eq (by unfold D;ring))
      (mul_le_mul_of_nonneg_right t (exp_nonneg _)))
  have j : 1 + log (2+b) + v*a ≤ (m+5+v)*a := by
    have f : 1 ≤ exp (2*a) := one_le_exp (by linarith)
    have t := log_le_log (show 0 < 2+b by positivity)
      (show 2+b ≤ (2+m)*exp (2*a) by linarith)
    rw [log_mul (by positivity) (by positivity),log_exp] at t
    linarith [log_le_self (show 0 ≤ 2+m by positivity),le_mul_of_one_le_right u p]
  refine (mul_le_mul_of_nonneg_right g (exp_nonneg _)).trans ?_
  rw [←exp_add,exp_le_exp,overheadCost]
  unfold D
  linarith only [mul_le_mul_of_nonneg_left j k]
end Magnets
