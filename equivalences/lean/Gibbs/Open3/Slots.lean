import Gibbs.Open3.Surface

/-! # Integer bounds for the mesh after leaving a full step on each side -/
noncomputable section
open Finset Real
open scoped Classical
namespace Gibbs.Open3.Slab
open Gibbs.Loop (Frame)
variable {d n T L : ℕ} {α M : ℝ}

lemma slots_cover (T n L : ℕ) : L < (slots T n L + 2) * meshStep T n := by
  refine (Nat.div_lt_iff_lt_mul (by have := step_ge T n; omega : 0 < meshStep T n)).mp ?_
  unfold slots
  omega

lemma slots_fit (T n L : ℕ) : slots T n L * meshStep T n ≤ L :=
  le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.div_mul_le_self ..)

lemma width_linear (ξ : Frame d) (h : 0 < slots T n L) :
    ((physical ξ n L).w:ℝ)+1 ≤ ((pitch T:ℝ)+1) * height n * slots T n L := by
  have u := slots_cover T n L
  have k : L < 3*slots T n L * meshStep T n :=
    u.trans_le (Nat.mul_le_mul_right _ (by omega))
  have l : 2*L+1 ≤ (pitch T + 1) * height n * slots T n L := by
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    rw [pitch,show 6*meshFactor T * height n * slots T n L =
      2*(3*slots T n L * meshStep T n) by unfold meshStep;ring]
    omega
  change (↑(2*L):ℝ)+1 ≤ _
  exact_mod_cast l

lemma height_real (n : ℕ) : (height n : ℝ) = 1000*((n:ℝ)+1) := by simp [height]

lemma height_ge (n : ℕ) : (n:ℝ)+1 ≤ height n := by
  rw [height_real]
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma height_one (n : ℕ) : 1 ≤ (height n:ℝ) :=
  le_trans (by simp : 1 ≤ (n:ℝ)+1) (height_ge n)

lemma cubic (p : 0 ≤ M) : M^3 ≤ 27 * exp M := by
  have k : M/3 ≤ exp (M/3) := by linarith [add_one_le_exp (M/3)]
  have h := pow_le_pow_left₀ (by positivity) k 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(M/3) = M by ring] at h
  linarith

lemma step_limit (v : (pitch T:ℝ) ≤ height n) :
    3*(meshStep T n:ℝ) ≤ exp (height n) := by
  have j : 27 ≤ (height n:ℝ) := by exact_mod_cast (show 27 ≤ height n by unfold height;omega)
  have p := Nat.cast_nonneg (α := ℝ) (height n)
  have w : (height n:ℝ)^2 ≤ exp (height n) := by
    linarith [mul_le_mul_of_nonneg_right j (sq_nonneg (height n:ℝ)),cubic p]
  refine le_trans ?_ w
  rw [pitch,Nat.cast_mul,Nat.cast_ofNat] at v
  rw [meshStep,Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_right v p,sq_nonneg (height n:ℝ)]

end Gibbs.Open3.Slab
