import Gibbs.Entropy.Coordinates
import Gibbs.Quantum.Pressure
import Gibbs.Tables.Spatial

/-! # An entropy inequality retaining both second moments -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Response
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ τ ν : State μ} {A B X Z : Op μ}
  {d R r s α ℓ : ℕ} {H : Sample d} {F : Family d} {Λ I S Q T : Region d}
  {J a c C u v ε δ W t : ℝ} {D K : Energy μ}

lemma moments (ρ σ : State μ) (A : Op μ) :
    (∑ x, (ρ.budget σ A x)^2) =
      (2/3) * ((ρ.mean (Aᴴ*A)).re + 2*(σ.mean (A*Aᴴ)).re) := by
  rw [ρ.mean_sq σ,ρ.mean_sq_rev σ,Fintype.sum_prod_type]
  simp only [State.budget,mul_pow,sq_sqrt (weight_nonneg (ρ.pos _) (σ.pos _))]
  simp only [weight,mul_assoc,add_mul,sum_add_distrib,← mul_sum]

theorem paired (h : σ.Faithful) (A : Op μ) :
    ‖ρ.mean A - σ.mean A‖^2 ≤ ρ.entropy σ *
    ((2/3)*((ρ.mean (Aᴴ*A)).re + 2*(σ.mean (A*Aᴴ)).re)) := by
  have g : ‖ρ.mean A - σ.mean A‖ ≤ ∑ x, ρ.cost σ x * ρ.budget σ A x := by
    rw [State.mean_sub,Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    exact sharp_scalar_test (ρ.pos i) (h j) _ _
  apply (pow_le_pow_left₀ (norm_nonneg _) g 2).trans
  apply (sum_mul_sq_le_sq_mul_sq univ (ρ.cost σ) (ρ.budget σ A)).trans
  rw [State.cost_total _ _ h,moments]

end Gibbs.Response
