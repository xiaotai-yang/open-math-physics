import Magnets.Rare.Scale
import Magnets.Contour.Barrier

/-! # Enough independent attempts and a lower bound on the test surface -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

open Filter Percolation
variable {n : ℕ} {K g β p A m C c : ℝ} {l : Law} {r : Anisotropy}

namespace Rare
variable {i j k M D L : ℕ} {a : Site d} {b v α : ℝ}

lemma failure (d : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, exp (-(trials n:ℝ) * exp (-depth n)) ≤ (volume d n)^(-A) := by
  filter_upwards [depth_grows.eventually_ge_atTop (8*d*A)] with n r
  have p := depth_nn n
  have u : 4 * d * A * depth n ≤ exp (depth n) - 1 := by
    linarith [mul_le_mul_of_nonneg_right r p,quadratic_le_exp_of_nonneg p]
  have y := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (exp (2*depth n))).le
    (exp_nonneg (-depth n))
  rw [←exp_add,show 2*depth n + -depth n = depth n by ring,add_mul,one_mul] at y
  have j : log (volume d n) = 4 * d * depth n := by
    rw [volume,log_pow,depth];ring
  rw [rpow_def_of_pos (volume_pos _ _),j,exp_le_exp]
  unfold trials
  linarith only [u,y,exp_le_one_iff.mpr (neg_nonpos.mpr p)]

def gain (d D : ℕ) (C : ℝ) :=
  (1 / (4*d*(C*2^D)))^(((d-1:ℕ):ℝ)/D)

lemma gain_pos (u : 2 ≤ d) (D : ℕ) (p : 0 < C) : 0 < gain d D C := by
  have : 0 < d := by omega
  unfold gain
  positivity

lemma gained (u : 2 ≤ d) (_h : 0 < D) (p : 0 < C) (n : ℕ) :
    gain d D C * (log (volume d n)) ^ (((d-1:ℕ):ℝ)/D) ≤
    Contour.area d (width D C n) := by
  have v : 0 < d := by omega
  have y : 0 ≤ log (volume d n) := by
    rw [volume,log_pow]; exact mul_nonneg (by positivity) (log_nonneg (by simp))
  have e : 1 / (4*d*(C*2^D)) * log (volume d n) = depth n / (C*2^D) := by
    rw [volume,log_pow,depth]; field_simp
  have b : 0 ≤ depth n/(C*2^D) := div_nonneg (depth_nn _) (by positivity)
  rw [gain,←mul_rpow (by positivity) y,e,div_eq_mul_inv _ (D:ℝ),
    mul_comm _ (D:ℝ)⁻¹,rpow_mul_natCast b,Contour.area]
  exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le _

end Rare
end Magnets
