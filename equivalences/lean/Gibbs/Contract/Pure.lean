import Gibbs.Sandwich.Uniform
import Gibbs.Moment.Shift

/-! # Norm bounds for compression to a rank-one factor -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Contract
open Register Purity Alignment Double Remote Direct Sandwich

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] {ρ : State μ} {σ : State κ} {A B : Op κ} {X Y : Op (μ × κ)}
variable {d n m p s r k : ℕ} {Λ I S : Region d} {x y : Site d} {D G : Layout d}
  {a b c C ε δ : ℝ} {i : I ⊆ Λ}


lemma proj (h : Alignment.Pure ρ) : Projection ρ.mat := ⟨ρ.psd.isHermitian,h.idempotent⟩

lemma support_mean (h : Alignment.Pure ρ) : ρ.mean ρ.mat = 1 := by
  rw [State.mean,h.idempotent,State.trace_mat]

lemma detect (h : Alignment.Pure ρ) (A : Op κ) : ‖A‖ ≤ ‖ρ.mat ⊗ₖ A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq,sq,←l2_opNorm_conjTranspose_mul_self,←l2_opNorm_conjTranspose_mul_self,
    conjTranspose_kronecker,ρ.psd.isHermitian.eq,←mul_kronecker_mul,h.idempotent]
  refine norm_of_hermitian_tests (posSemidef_conjTranspose_mul_self _).isHermitian
    (norm_nonneg _) fun σ => ?_
  have m := (ρ.prod σ).mean_bound (ρ.mat ⊗ₖ (Aᴴ*A))
  rw [State.prod_mean,support_mean h,one_mul] at m
  exact m

lemma cancel (h : Alignment.Pure ρ) (q : ρ.mat ⊗ₖ A = ρ.mat ⊗ₖ B) : A = B := by
  apply State.separates
  intro σ
  simpa only [State.prod_mean,support_mean h,one_mul] using congrArg (ρ.prod σ).mean q

end Gibbs.Contract
