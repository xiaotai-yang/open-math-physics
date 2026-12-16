import Gibbs.Copy.Probe

/-! # Removing the regularization in each Pauli test -/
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

lemma compressed (m : Mix Y τ ρ ε) (U B : Op μ) :
    trace (B * (ρ.eval sqrt * (compress Y τ ρ ε U * ρ.eval sqrt))) =
      probe Y B U + (ε:ℂ) * (probe (τ.eval sqrt) B U - probe Y B U) := by
  rw [←Matrix.mul_assoc (ρ.eval sqrt),m.sandwich,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  change _ = trace (B*(Y*U*Yᴴ)) + (ε:ℂ) *
    (trace (B*(τ.eval sqrt * U * (τ.eval sqrt)ᴴ)) - trace (B*(Y*U*Yᴴ)))
  rw [τ.sqrt_hermitian.eq]
  ring

lemma uncompressed (ρ : State μ) (U B : Op μ) :
    trace (B * (ρ.eval sqrt * (U * ρ.eval sqrt))) = probe (ρ.eval sqrt) B U := by
  change _ = trace (B*(ρ.eval sqrt * U * (ρ.eval sqrt)ᴴ))
  rw [ρ.sqrt_hermitian.eq,Matrix.mul_assoc (ρ.eval sqrt)]

lemma pauli (m : Mix Y τ ρ ε) (p : U ∈ unitary _)
    (h : matHsNorm (U * ρ.eval sqrt - compress Y τ ρ ε U * ρ.eval sqrt) ≤ β) (B : Op μ) :
    ‖probe Y B U - probe (ρ.eval sqrt) B U‖ ≤ (β+2*ε)*‖B‖ := by
  have a := scalar_test h ρ B
  rw [uncompressed,compressed m] at a
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (probe Y B U +
    (ε:ℂ) * (probe (τ.eval sqrt) B U - probe Y B U)) _).trans
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg m.pos.le]
  have b := (norm_sub_le _ _).trans
    (add_le_add (probe_norm (lhs_root τ) p B) (probe_norm (hs_one m.norm) p B))
  exact (add_le_add a (mul_le_mul_of_nonneg_left b m.pos.le)).trans_eq (by ring)

end Copy
end Gibbs
