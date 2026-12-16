import Gibbs.Purity.Decoupling

/-! # A test on the observed register and its buffer

The only input is approximate independence in one pure reference state.
The test commutes with the far register. The resulting estimates hold
for arbitrary inputs with a memory of any dimension.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ : State μ} {σ : State ι} {τ : State κ} {δ : ℝ}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}

theorem test (h : Together f g) (v : Pure ρ)
    (a : Within (ρ.onAlgebra h.joint) (σ.prod τ) δ) :
    ∃ F, Contraction.Effect F ∧ Fixed g F ∧ (ρ.mean F).re ≤ δ ∧ Decouples f σ F := by
  letI := σ.has_index
  letI := τ.has_index
  obtain ⟨x,b⟩ := v
  let T := (normalized h.joint x ρ)ᴴ
  have k : Compression f (first ι κ) σ (success σ κ) T := by
    refine ⟨is_projection σ,success_inside σ,?_,?_⟩
    · intro A
      rw [← h.left]
      exact normalized_adjoint h.joint x ρ _
    · rw [show T = (normalized h.joint x ρ)ᴴ from rfl,Matrix.l2_opNorm_conjTranspose]
      exact normalized_norm _ b
  refine ⟨_,k.effect,compressed_commutes (s := second ι κ) ?_ (success_outside σ),
    reference_cost h.joint b σ τ a,k.decouples⟩
  intro A
  rw [← h.right,StarAlgHom.comp_apply,right_test]
  exact normalized_adjoint h.joint x ρ _

end Purity
end Gibbs
