import Magnets.Wave.Scale

/-! # Uniform estimate for a word of contractions -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable {n : ℕ} {c w r z δ H : ℝ} {S U V W : Op μ}

open Gibbs.Copy
variable {i j k m : ℕ}

def Progress (D : Energy μ) (s : ℝ) (Y S : Op μ) (n i : ℕ) (x v y : ℝ) :=
  Track D s Y S (i * charge n x) (i * toll n (rate 8 x) (exp (v*x)*√y))

lemma progress_start (D : Energy μ) (s : ℝ) (Y : Op μ) (n : ℕ) (x v y : ℝ) :
    Progress D s Y 1 n 0 x v y := by
  simpa only [Progress,Nat.cast_zero,zero_mul] using Track.start D s Y

lemma Progress.next (k : Progress D s Y S n i x v y)
    (h : Scale n m x) (b : i ≤ m) (l : 1 ≤ n) (o : (n:ℝ)*s = 1/2)
    (r : ‖S‖ ≤ 1) (f : ‖D.slide s S‖ ≤ exp x) (g : ‖D.slide (-s) S‖ ≤ exp x)
    (u : Letter D s Y U (rate 8 x) (exp (v*x)*√y)) :
    Progress D s Y (U*S) n (i+1) x v y := by
  have t := Track.step k r (h.small (Nat.cast_le.mpr b)) u (rate_pos 8 x)
    (rate_one (by norm_num) (zero_le_one.trans h.large)) l o f g
  rw [Progress,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
  exact t

lemma Progress.end_bound (k : Progress D s Y S n m x v y)
    (h : Scale n m x) (j : 1 ≤ n) (o : (n:ℝ)*s = 1/2)
    (e : ∀ t, D.slide t S = S)
    (f : matHsNorm Y = 1) (g : 1 ≤ matHsNorm (Rows.rowMap D Y S)) (p : 0 ≤ y) :
    exp (-2 * exponent n v * x) ≤ y := by
  have u := h.pay (Track.finish k (mul_nonneg (Nat.cast_nonneg _) (charge_pos _ _)) j o e f g)
  have l : exp (-(exponent n v*x)) ≤ √y := by
    rw [exp_neg,inv_le_iff_one_le_mul₀' (exp_pos _)]
    exact u
  have z := pow_le_pow_left₀ (exp_nonneg _) l 2
  rw [←exp_nat_mul,sq_sqrt p] at z
  exact (congrArg exp (show -2 * exponent n v * x =
    ((2:ℕ):ℝ) * -(exponent n v*x) by push_cast; ring)).le.trans z

def overhead (n : ℕ) := 32 + ((n+1:ℕ):ℝ) + (survival n)⁻¹
def sizeCost (n m : ℕ) (b : ℝ) := overhead n + log (m+2:ℝ) + b

lemma overhead_large (n : ℕ) : 32 ≤ overhead n := by
  have p := survival_pos n
  unfold overhead
  linarith [inv_nonneg.mpr p.le,Nat.cast_nonneg (α:=ℝ) (n+1)]

lemma scale_size (n m : ℕ) (p : 0 ≤ b) : Scale n m (sizeCost n m b) := by
  have q := survival_pos n
  have h := log_nonneg (show 1 ≤ (m:ℝ)+2 by linarith [Nat.cast_nonneg (α:=ℝ) m])
  have k := overhead_large n
  have u := add_one_le_exp (sizeCost n m b)
  have r : overhead n ≤ sizeCost n m b := by unfold sizeCost;linarith
  refine ⟨by linarith,by linarith,?_,?_,?_⟩
  · unfold overhead at r
    linarith [inv_nonneg.mpr q.le]
  · rw [← inv_le_iff_one_le_mul₀ q]
    unfold overhead at r
    linarith [Nat.cast_nonneg (α:=ℝ) (n+1)]
  · refine (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← log_le_iff_le_exp (by positivity)]
    unfold sizeCost
    linarith

end Magnets.Wave
