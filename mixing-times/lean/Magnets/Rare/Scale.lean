import Magnets.Dilution.Scale

/-! # Trading the side of a rare cube for the logarithm of the volume -/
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

/-- The logarithm of the big side divided by four. -/
def depth (n : ℕ) : ℝ := log ((n:ℝ)+1)/4

def width (D : ℕ) (C : ℝ) (n : ℕ) : ℕ :=
  ⌊(depth n / (C*2^D)) ^ ((D:ℝ)⁻¹)⌋₊

def trials (n : ℕ) : ℕ := ⌊exp (2*depth n)⌋₊

lemma depth_nn (n : ℕ) : 0 ≤ depth n := div_nonneg (log_nonneg (by simp)) (by norm_num)

lemma depth_grows : Tendsto depth atTop atTop :=
  (tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num)

lemma width_grows (h : 0 < D) (p : 0 < C) : Tendsto (width D C) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity : (0:ℝ) < (D:ℝ)⁻¹)).comp
    (depth_grows.atTop_div_const (by positivity)))

lemma paid (h : 0 < D) (p : 0 < C) (k : 1 ≤ width D C n) :
    C*((width D C n:ℝ)+1)^D ≤ depth n := by
  let x := depth n / (C*2^D)
  have o := depth_nn n
  have m : 0 ≤ x := by unfold x; positivity
  have l : (width D C n:ℝ) ≤ x ^ (D:ℝ)⁻¹ := Nat.floor_le (by positivity)
  have j : (width D C n:ℝ) + 1 ≤ 2 * x ^ (D:ℝ)⁻¹ := by
    have b : 1 ≤ (width D C n:ℝ) := by exact_mod_cast k
    linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) j D) p.le).trans_eq
  rw [mul_pow,rpow_inv_natCast_pow m h.ne',←mul_assoc]
  exact mul_div_cancel₀ _ (by positivity)

lemma room (h : 0 < D) (p : 1 ≤ C) (k : 1 ≤ width D C n) :
    trials n * (width D C n+1) ≤ n+1 := by
  have o := depth_nn n
  have b : (width D C n:ℝ)+1 ≤ depth n := by
    apply le_trans _ (paid h (zero_lt_one.trans_le p) k)
    exact (le_self_pow₀ (by simp) h.ne').trans
      (le_mul_of_one_le_left (by positivity) p)
  have r : (trials n:ℝ) ≤ exp (2*depth n) := Nat.floor_le (by positivity)
  have e : (width D C n:ℝ)+1 ≤ exp (2*depth n) := by
    linarith [add_one_le_exp (2*depth n)]
  have g := mul_le_mul r e (by positivity) (exp_nonneg _)
  rw [←exp_add,show 2*depth n+2*depth n = log ((n:ℝ)+1) by unfold depth;ring,
    exp_log (by positivity)] at g
  exact_mod_cast g

end Rare
end Magnets
