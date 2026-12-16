import Gibbs.Double.Window
import Gibbs.Double.Tensor

/-! # Canonical purification preserves independence between regions -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ν : Type*} [Fintype ν] [DecidableEq ν]
  {δ ε : ℝ}

lemma four_tests {ρ σ : State ((μ × ν) × (ι × κ))}
    (h : ∀ (A : Op μ) (B : Op ν) (C : Op ι) (D : Op κ),
      ρ.mean ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)) = σ.mean ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D))) :
    Within ρ σ 0 := by
  apply tensor_states
  intro X Y
  induction X using tensor_induction with
  | zero => simp
  | add A B i j => rw [add_kronecker,State.mean_add,State.mean_add,i,j]
  | tensor A B =>
    induction Y using tensor_induction with
    | zero => simp
    | add C D i j => rw [kronecker_add,State.mean_add,State.mean_add,i,j]
    | tensor C D => exact h A B C D

variable [Nonempty ι] [Nonempty κ]

lemma independent (ρ : State μ) (η : State ν) (f : Op ι →⋆ₐ[ℂ] Op μ)
    (g : Op κ →⋆ₐ[ℂ] Op ν) :
    Within ((doubled (ρ.prod η) (tensorOp f g)).onAlgebra (shuffle ι κ))
      ((doubled ρ f).prod (doubled η g)) 0 := by
  apply four_tests
  intro A B C D
  rw [State.onAlgebra_mean,shuffle_test,doubled_test,trans_tensor,tensor_test,tensor_test,
    prod_sqrt,← mul_kronecker_mul,← mul_kronecker_mul,← mul_kronecker_mul,trace_kronecker,
    State.prod_mean,doubled_test,doubled_test]

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma from_product (ω : State α) (ρ : State μ) (η : State ν)
    (j : Op (μ × ν) →⋆ₐ[ℂ] Op α) (f : Op ι →⋆ₐ[ℂ] Op μ)
    (g : Op κ →⋆ₐ[ℂ] Op ν)
    (w : windowGap ω (tensorOp f g) j ≤ ε)
    (h : Within (ω.onAlgebra j) (ρ.prod η) δ) :
    Within ((doubled ω (j.comp (tensorOp f g))).onAlgebra (shuffle ι κ))
      ((doubled ρ f).prod (doubled η g)) (ε+2*Real.sqrt δ) := by
  have p := ((window w).trans (h.doubled (tensorOp f g))).restrict (shuffle ι κ)
  exact (p.trans (independent ρ η f g)).relax (add_zero _).le

end Double
end Gibbs
