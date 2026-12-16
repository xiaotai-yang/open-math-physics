import Gibbs.Entropy.Path
import Gibbs.Quantum.TestBound

/-!
# Pinning the support in Pinsker's inequality
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.State
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)

lemma covered_cost (h : ρ.Covered σ) :
    (∑ x, ρ.cost σ x ^ 2) = ρ.entropy σ := by
  rw [Fintype.sum_prod_type]
  have m (i j) : ρ.cost σ (i,j) ^ 2 =
      divergence (ρ.p i) (σ.p j) * ‖ρ.overlap σ i j‖^2 := by
    rcases (σ.pos j).eq_or_lt with e|e
    · by_cases hi : ρ.p i = 0
      · simp [cost,divergence,hi,← e]
      · have hz : ρ.overlap σ i j = 0 := by
          by_contra hk
          exact (h i j hi hk).ne e
        simp [cost,hz]
    · exact (mul_pow _ _ _).trans (congrArg (· * ‖ρ.overlap σ i j‖^2)
        (sq_sqrt (divergence_nonneg (ρ.pos i) e)))
  simp only [m,divergence,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  rw [ρ.weighted_row σ ρ.p, ρ.weighted_col σ σ.p, ρ.sum, σ.sum, sub_add_cancel, entropy_spectral]

theorem covered_pinsker (hs : ρ.Covered σ) (A : Op ι) :
    ‖ρ.mean A - σ.mean A‖ ^ 2 ≤ 2 * ρ.entropy σ * ‖A‖ ^ 2 := by
  have h : ‖ρ.mean A - σ.mean A‖ ≤ ∑ x, ρ.cost σ x * ρ.budget σ A x := by
    rw [mean_sub, Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rcases (σ.pos j).eq_or_lt with e|e
    · by_cases hi : ρ.p i = 0
      · simp [cost,divergence,hi,← e]
      · have hz : ρ.overlap σ i j = 0 := by
          by_contra hk
          exact (hs i j hi hk).ne e
        simp [cost,hz]
    · exact sharp_scalar_test (ρ.pos i) e _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq univ (ρ.cost σ) (ρ.budget σ A)).trans
  have h0 : 0 ≤ ρ.entropy σ := (ρ.covered_cost σ hs) ▸
    (sum_nonneg fun x _ => sq_nonneg (ρ.cost σ x))
  rw [covered_cost _ _ hs]
  calc
    _ ≤ ρ.entropy σ * (2 * ‖A‖^2) :=
      mul_le_mul_of_nonneg_left (ρ.budget_total σ A) h0
    _ = _ := by ring

end Gibbs.State
