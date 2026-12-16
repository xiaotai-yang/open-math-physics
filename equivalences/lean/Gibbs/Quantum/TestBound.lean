import Gibbs.Analysis.EntropyScalar
import Gibbs.Quantum.Gibbs

/-!
# The sharp test inequality from the same two frames

The scalar inequality uses weights (2/3)(p+2q). The two orthonormal bases may
be different. Only their overlaps and the row/column bounds enter.
-/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs

def divergence (p q : ℝ) := p * (log p - log q) - p + q
def weight (p q : ℝ) := 2/3 * (p + 2*q)

lemma divergence_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ divergence p q :=
  (sq_nonneg _).trans (scalar_hellinger hp hq)

lemma weight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ weight p q := by
  unfold weight
  positivity

lemma sharp_scalar_test {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (z w : ℂ) :
    ‖((p-q : ℝ) : ℂ) * z * w‖ ≤
      (√(divergence p q) * ‖z‖) * (√(weight p q) * ‖w‖) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_mul_mul_comm,
    ← Real.sqrt_mul (divergence_nonneg hp hq), mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (entropy_scalar hp hq)

namespace State
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (ρ σ : State ι)

def cost (x : ι × ι) : ℝ :=
  √(divergence (ρ.p x.1) (σ.p x.2)) * ‖ρ.overlap σ x.1 x.2‖

def budget (A : Op ι) (x : ι × ι) : ℝ :=
  √(weight (ρ.p x.1) (σ.p x.2)) * ‖ρ.mixed σ A x.2 x.1‖

lemma cost_total (hs : σ.Faithful) : (∑ x, ρ.cost σ x ^ 2) = ρ.entropy σ := by
  rw [Fintype.sum_prod_type]
  simp only [cost, mul_pow, sq_sqrt (divergence_nonneg (ρ.pos _) (hs _))]
  simp only [divergence,
    add_mul, sub_mul, sum_add_distrib, sum_sub_distrib]
  rw [ρ.weighted_row σ ρ.p, ρ.weighted_col σ σ.p, ρ.sum, σ.sum, sub_add_cancel, entropy_spectral]

lemma budget_total (A : Op ι) : (∑ x, ρ.budget σ A x ^ 2) ≤ 2 * ‖A‖ ^ 2 := by
  let N := ρ.mixed σ A
  have h₁ : ∑ i, ∑ j, ρ.p i * ‖N j i‖^2 ≤ ‖A‖ ^ 2 := by
    simp only [← mul_sum]
    calc
      _ ≤ ∑ i, ρ.p i * ‖N‖ ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_col_le N i) (ρ.pos i)
      _ = _ := by rw [← sum_mul, ρ.sum, one_mul, norm_mixed]
  have h₂ : ∑ i, ∑ j, σ.p j * ‖N j i‖^2 ≤ ‖A‖ ^ 2 := by
    rw [sum_comm]
    simp only [← mul_sum]
    calc
      _ ≤ ∑ j, σ.p j * ‖N‖ ^ 2 :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_row_le N j) (σ.pos j)
      _ = _ := by rw [← sum_mul, σ.sum, one_mul, norm_mixed]
  rw [Fintype.sum_prod_type]
  simp only [budget, mul_pow, sq_sqrt (weight_nonneg (ρ.pos _) (σ.pos _))]
  simp only [weight,
    mul_assoc, add_mul, sum_add_distrib, ← mul_sum] at *
  dsimp [N] at *
  linarith

/-- The sharp quantum Pinsker inequality, in dual form. -/
theorem pinsker_sharp (hs : σ.Faithful) (A : Op ι) :
    ‖ρ.mean A - σ.mean A‖ ^ 2 ≤ 2 * ρ.entropy σ * ‖A‖ ^ 2 := by
  have h : ‖ρ.mean A - σ.mean A‖ ≤ ∑ x, ρ.cost σ x * ρ.budget σ A x := by
    rw [mean_sub, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro i _
    refine (norm_sum_le _ _).trans ?_
    apply sum_le_sum
    intro j _
    exact sharp_scalar_test (ρ.pos i) (hs j) _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq univ (ρ.cost σ) (ρ.budget σ A)).trans
  rw [cost_total _ _ hs]
  calc
    _ ≤ ρ.entropy σ * (2 * ‖A‖^2) :=
      mul_le_mul_of_nonneg_left (ρ.budget_total σ A) (ρ.entropy_nonneg σ hs)
    _ = _ := by ring

end State
end Gibbs
