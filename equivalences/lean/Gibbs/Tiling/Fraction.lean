import Gibbs.Tiling.Residual

/-! # One round loses a fixed fraction of the remaining error bound -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
def period (b n : ℕ) := (b+6)*n
def ratio (b : ℕ) := 1 - 1/(b+6:ℝ)^2

lemma ratio_pos (b : ℕ) : 0 < ratio b := by
  have h : 1 < (b+6:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
  unfold ratio
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr h)

lemma ratio_lt (b : ℕ) : ratio b < 1 :=
  sub_lt_self _ (by positivity)

lemma gap (b : ℕ) (z : 0 < n) (k : m ≤ n) : 2 * (n+m) < period b n := by
  rw [period,add_mul]
  omega

lemma band_bound (z : 0 < n) (k : m ≤ n) (v : 16*m ≤ p*n) :
    (2*(n+m:ℝ)+1)^2 - (2*(n:ℝ)+1)^2 ≤ p*n^2 := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast z
  have c : (m:ℝ) ≤ n := by exact_mod_cast k
  calc
    _ = 4*m*(2*n+m+1:ℝ) := by ring
    _ ≤ 4*m*(4*n:ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 16*m*n := by ring
    _ ≤ _ := by rw [sq,←mul_assoc p]; exact mul_le_mul_of_nonneg_right v (by positivity)

lemma improve (b : ℕ) (u : 0 < p) (z : 0 < n) (k : m ≤ n) (v : 16*m ≤ p*n) :
    ((2*(n+m:ℝ)+1)^2 - (2*(n:ℝ)+1)^2) +
      p*((period b n:ℝ)^2-(2*(n+m:ℝ)+1)^2) ≤
      (period b n:ℝ)^2 * (p*ratio b) := by
  have e : (period b n:ℝ)^2 * (p*ratio b) = p*(period b n:ℝ)^2 - p*n^2 := by
    simp only [period,ratio,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  have a : 2*(n:ℝ)^2 ≤ (2*(n+m:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left a u.le,band_bound z k v]

end Gibbs.Tiling
