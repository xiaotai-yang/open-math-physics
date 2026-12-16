import Gibbs.Recovery.Action

/-! # Canonical vector identities, also after restriction -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Recovery
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

def VectorState (f : Op κ →⋆ₐ[ℂ] Op μ) (e : Op ι →⋆ₐ[ℂ] Op μ)
    (X : Op μ) (δ : State (κ × ι)) : Prop :=
  ∀ L, trace (Xᴴ * act f e L X) = δ.mean L

variable {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op ι →⋆ₐ[ℂ] Op μ}
  {X : Op μ} {δ : State (κ × ι)}

lemma VectorState.product (p : VectorState f e X δ) (L M : Op (κ × ι)) :
    trace ((act f e L X)ᴴ * act f e M X) = δ.mean (Lᴴ * M) := by
  rw [act_adjoint, ← act_mul,p]

lemma VectorState.restrict {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (p : VectorState f e X δ) (g : Op ι' →⋆ₐ[ℂ] Op κ) :
    VectorState (f.comp g) e X (δ.onAlgebra (levels ι g)) := by
  intro L
  rw [State.onAlgebra_mean,← p]
  simp only [act,block_levels,StarAlgHom.comp_apply]

variable [Nonempty ι] (ρ : State μ) (e : Op ι →⋆ₐ[ℂ] Op μ)

theorem canonical_vector :
    VectorState (StarAlgHom.id ℂ (Op μ)) e (ρ.eval Real.sqrt) (canonical ρ e) := by
  intro L
  rw [State.mean,trace_blocks,ρ.sqrt_hermitian.eq]
  simp only [act,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [canonical_block,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm _ (e _)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (ρ.eval Real.sqrt)]
  simp only [Matrix.mul_assoc]
  rfl

theorem window_vector (f : Op κ →⋆ₐ[ℂ] Op μ) :
    VectorState f e (ρ.eval Real.sqrt) ((canonical ρ e).onAlgebra (levels ι f)) :=
  (canonical_vector ρ e).restrict f

end Gibbs.Recovery
