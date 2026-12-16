import Gibbs.Regularization.Exterior
import Gibbs.Double.Amplitude

/-! # Linear tests of one copied observable -/
noncomputable section
open Matrix Finset Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Ordered Equilibrium
open Double Recovery Regularization
namespace Copy

variable {μ α : Type} [Fintype μ] [DecidableEq μ] [Fintype α]
  {A B U Y : Op μ} {ρ τ : State μ} {δ ε C M s t l : ℝ}
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {β : ℝ}

def probe (Y B : Op μ) : Op μ →ₗ[ℂ] ℂ where
  toFun U := trace (B * (Y*U*Yᴴ))
  map_add' := by
    intros
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_add,trace_add]
  map_smul' := by
    intros
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul];rfl

omit [DecidableEq μ] in
lemma probe_eq (Y B U : Op μ) : probe Y B U = trace (Yᴴ * (B*Y*U)) := by
  change trace (B*(Y*U*Yᴴ)) = _
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,trace_mul_comm]

lemma probe_norm (b : matHsNorm Y = 1) (u : U ∈ unitary _) (B : Op μ) :
    ‖probe Y B U‖ ≤ ‖B‖ := by
  rw [probe_eq]
  apply (norm_trace_mul_le_hsNorm _ _).trans
  rw [matHsNorm_conjTranspose,b,one_mul,matHsNorm_mul_unitary_right u]
  exact hs_op b

lemma scalar_test (h : matHsNorm (A-B) ≤ β) (ρ : State μ) (C : Op μ) :
    ‖trace (C*(ρ.eval sqrt * A)) - trace (C*(ρ.eval sqrt * B))‖ ≤ ‖C‖*β := by
  rw [←trace_sub,←Matrix.mul_sub,←Matrix.mul_sub,←Matrix.mul_assoc]
  exact (norm_trace_mul_le_hsNorm _ _).trans (mul_le_mul (hs_op (lhs_root ρ))
    h (matHsNorm_nonneg _) (norm_nonneg _))

end Copy
end Gibbs
