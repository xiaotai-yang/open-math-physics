import Gibbs.Alignment.Commutant

/-!
# Local alignment for an arbitrary subsystem inclusion

The inverse square roots below vanish on kernels. No dimension loss
is paid in passing from the contraction to the aligning unitary.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {x y : Ket μ} {ρ σ : State μ} {δ : ℝ}

lemma match_contraction (f : Op ι →⋆ₐ[ℂ] Op μ) (p : Renders x ρ) (q : Renders y σ) :
    ∃ W : Op μ, Fixed f W ∧ ‖W‖ ≤ 1 ∧
      trace (yᴴ * (W * x)) =
      trace ((σ.onAlgebra f).eval Real.sqrt * (ρ.onAlgebra f).eval Real.sqrt) := by
  let T := normalized f x ρ
  let S := normalized f y σ
  refine ⟨S*Tᴴ,?_,?_,?_⟩
  · intro A
    rw [Commute,SemiconjBy,Matrix.mul_assoc,normalized_adjoint,
      ← Matrix.mul_assoc,← normalized_intertwines,Matrix.mul_assoc]
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_one₀ (normalized_norm f q) (norm_nonneg _) (normalized_norm f p)
  · have a : yᴴ * S = (vec ((σ.onAlgebra f).eval Real.sqrt))ᴴ := by
      rw [← normalized_pull f q,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc S,← Matrix.mul_assoc yᴴ,a,normalized_pull f p,vec_inner,
      (σ.onAlgebra f).sqrt_hermitian.eq]

lemma match_unitary (f : Op ι →⋆ₐ[ℂ] Op μ) (p : Renders x ρ) (q : Renders y σ)
    (h : Within (ρ.onAlgebra f) (σ.onAlgebra f) δ) :
    ∃ U ∈ Matrix.unitaryGroup μ ℂ, Fixed f U ∧
      2 - 2*(trace (yᴴ * (U*x))).re ≤ δ := by
  letI := ρ.has_index
  letI := (ρ.onAlgebra f).has_index
  obtain ⟨W,a,b,c⟩ := match_contraction f p q
  obtain ⟨U,u,e,k⟩ := unitary_improves (x*yᴴ) a b
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc U,trace_mul_comm (U*x),c] at k
  exact ⟨U,u,e,le_trans (by linarith) (le_trans (overlap_distance _ _) h)⟩

end Alignment
end Gibbs
