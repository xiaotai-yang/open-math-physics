import Gibbs.Purity.Complement

/-! # A separated pair can be tested from either side -/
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
variable {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}
  {ρ : State μ} {δ : ℝ}

lemma swap_tensor (A : Op ι) (B : Op κ) :
    renameOp (Equiv.prodComm ι κ) (B ⊗ₖ A) = A ⊗ₖ B := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  exact mul_comm (B a b) (A i j)

lemma reverse_pair (h : Together f g) (k : Together g f) {σ : State ι} {τ : State κ}
    (t : Within (ρ.onAlgebra h.joint) (σ.prod τ) δ) :
    Within (ρ.onAlgebra k.joint) (τ.prod σ) δ := by
  let w := renameOp (Equiv.prodComm ι κ)
  have x : Within (ρ.onAlgebra k.joint) ((ρ.onAlgebra h.joint).onAlgebra w) 0 := by
    apply tensor_states
    intro A B
    rw [State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean,show w _ = _ from
      swap_tensor B A,Together.test,Together.test,(h B A).eq]
  have y : Within ((σ.prod τ).onAlgebra w) (τ.prod σ) 0 := by
    apply tensor_states
    intro A B
    rw [State.onAlgebra_mean,show w _ = _ from swap_tensor B A,State.prod_mean,
      State.prod_mean,mul_comm]
  exact ((x.trans (t.restrict w)).trans y).relax (by linarith)

end Purity
end Gibbs
