import Gibbs.Refinement.Track

/-! # Summing a sequence of norm changes with no logarithmic loss -/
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
open Register.Vacuum
open Rotation Scale Iteration
namespace Refinement
open Contraction
variable {d z M n k r s t a R L : ℕ} {H : Sample d} {F : Family d}
  {Λ I S T : Region d} {D G : Layout d} {δ ε η J : ℝ}
  {Ω Z : Op (Block H × G.V H.sites)} {w : Vacuum ((Layout.data d).pair G)}

open Filter Topology
variable {K : ℝ} {U : ℕ → Op (Block H × G.V H.sites)}

lemma rate_zero (K : ℝ) : Tendsto (rate K) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  simpa only [mul_zero] using h.const_mul K

lemma twice_rate (h : 0 < K) (n : ℕ) : 2*rate K (n+1) ≤ rate K n := by
  have b : exp (-1) ≤ 1/2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have a := (rate_drop h n).trans (mul_le_mul_of_nonneg_left b (rate_pos h n).le)
  linarith

variable {α : Type} [PseudoMetricSpace α] {f : ℕ → α} {C : ℝ}

lemma telescope (h : 0 < K) (p : 0 ≤ C)
    (b : ∀ n : ℕ, dist (f (n+1)) (f n) ≤ C*rate K n) (n m : ℕ) (j : n ≤ m) :
    dist (f m) (f n) + 2*C*rate K m ≤ 2*C*rate K n := by
  induction m, j using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    linarith only [dist_triangle (f (m+1)) (f m) (f n), b m, ih,
      mul_le_mul_of_nonneg_left (twice_rate h m) p]

lemma tail_bound (h : 0 < K) (p : 0 ≤ C)
    (b : ∀ n : ℕ, dist (f (n+1)) (f n) ≤ C*rate K n) (n m : ℕ) (j : n ≤ m) :
    dist (f m) (f n) ≤ 2*C*rate K n :=
  (le_add_of_nonneg_right (mul_nonneg (by positivity) (rate_pos h m).le)).trans
    (telescope h p b n m j)

theorem summable_changes (h : 0 < K) (p : 0 ≤ C)
    (b : ∀ n : ℕ, dist (f (n+1)) (f n) ≤ C*rate K n) : CauchySeq f := by
  rw [Metric.cauchySeq_iff']
  intro ε e
  have t : Tendsto (fun n => 2*C*rate K n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (rate_zero K).const_mul (2*C)
  obtain ⟨n,k⟩ := (t.eventually (gt_mem_nhds e)).exists
  exact ⟨n,fun m j => lt_of_le_of_lt (tail_bound h p b n m j) k⟩

theorem limit_bound (h : 0 < K) (p : 0 ≤ C)
    (b : ∀ n : ℕ, dist (f (n+1)) (f n) ≤ C*rate K n) {y : α}
    (e : Tendsto f atTop (𝓝 y)) (n : ℕ) :
    dist y (f n) ≤ 2*C*rate K n :=
  le_of_tendsto (e.dist tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun m j => tail_bound h p b n m j)

end Refinement
end Gibbs
