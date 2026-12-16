import Gibbs.Scale.Improvement
import Gibbs.Static.Stability

/-! # Quadratic improvement on a geometric sequence of radii -/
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

variable {C c K : ℝ}

def rate (K : ℝ) (n : ℕ) : ℝ := K * exp (-(2:ℝ)^n)

lemma rate_pos (h : 0 < K) (n : ℕ) : 0 < rate K n := by unfold rate; positivity

lemma rate_le (h : 0 < K) (k : K ≤ 1) (n : ℕ) : rate K n ≤ 1 :=
  (mul_le_of_le_one_right h.le (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))).trans k

lemma rate_sq (K : ℝ) (n : ℕ) :
    rate K n ^ 2 = K^2 * exp (-(2:ℝ)^(n+1)) := by
  rw [rate,mul_pow,sq (exp _),← exp_add,pow_succ]
  ring_nf

lemma remainder (l : 2 ≤ L) (hc : 0 < c) (k : K ≤ 1) (p : 0 < K)
    (t : exp (-c*s) ≤ K^2 * exp (-2)) (n : ℕ) :
    exp (-c*((L^n*s : ℕ):ℝ)) ≤ rate K n ^ 2 := by
  have u : exp (-c*s) ≤ 1 := exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  rw [Nat.cast_mul,mul_left_comm, exp_nat_mul]
  refine (pow_le_pow_of_le_one (exp_pos _).le u (Nat.pow_le_pow_left l n)).trans ?_
  apply (pow_le_pow_left₀ (exp_pos _).le t (2^n)).trans
  rw [mul_pow,← exp_nat_mul, rate_sq, Nat.cast_pow,Nat.cast_ofNat,pow_succ _ n,mul_neg]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have w := pow_le_pow_of_le_one (sq_nonneg K) (pow_le_one₀ p.le k)
    (show 1 ≤ (2:ℕ)^n by exact Nat.one_le_of_lt (by positivity))
  simpa only [pow_one] using w

lemma scalar_capped (h : 0 < C) (q : 0 < c) (l : 2 ≤ L) (e : 0 < ε) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ K ≤ 1 ∧ K ≤ ε ∧ ∀ s ≥ N, ∀ n : ℕ,
      C * (rate K n ^ 2 + exp (-c*((L^n*s : ℕ):ℝ))) ≤ rate K (n+1) := by
  let K := min ε (1/(2*(1+C)))
  have p : 0 < K := by unfold K; positivity
  have a : K * (2*(1+C)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have k : K ≤ 1 := by nlinarith [mul_pos p h]
  have g : C*(K^2+K^2) ≤ K := by
    nlinarith only [mul_le_mul_of_nonneg_right a p.le, sq_nonneg K]
  obtain ⟨N,t⟩ := exp_eventually_small zero_lt_one q
    (show 0 < K^2 * exp (-2) by positivity)
  refine ⟨K,N,p,k,min_le_left _ _,fun s r n => ?_⟩
  have b := remainder l q k p (by simpa using t s r) n
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl b) h.le).trans
  rw [rate_sq,← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right g (exp_pos _).le

lemma scalar (h : 0 < C) (q : 0 < c) (l : 2 ≤ L) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ K ≤ 1 ∧ ∀ s ≥ N, ∀ n : ℕ,
      C * (rate K n ^ 2 + exp (-c*((L^n*s : ℕ):ℝ))) ≤ rate K (n+1) := by
  obtain ⟨K,N,p,k,_,a⟩ := scalar_capped h q l zero_lt_one
  exact ⟨K,N,p,k,a⟩

end Iteration
end Gibbs
