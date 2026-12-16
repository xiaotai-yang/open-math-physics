import Gibbs.Rotation.Effect

/-! # Factorization of correlations in a tensor product with a spectator -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι ν γ α : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ]
  [Fintype α] [DecidableEq α]
variable {ρ : State μ} {σ : State ν} {δ ε : ℝ}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}
  {s : Op γ →⋆ₐ[ℂ] Op ν} {t : Op α →⋆ₐ[ℂ] Op ν}

def Split (ρ : State μ) (h : Together f g) (δ : ℝ) :=
  Within (ρ.onAlgebra h.joint) ((ρ.onAlgebra f).prod (ρ.onAlgebra g)) δ

def rearrange (ι γ κ α : Type)
    [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] :=
  renameOp (Equiv.prodProdProdComm ι κ γ α)

lemma arrange (A : Op ι) (B : Op γ) (C : Op κ) (D : Op α) :
    rearrange ι γ κ α ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)) = (A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D) := by
  ext x y : 1
  exact mul_mul_mul_comm (A x.1.1 y.1.1) (B x.2.1 y.2.1)
    (C x.1.2 y.1.2) (D x.2.2 y.2.2)

lemma Split.pair {j : Together f g} {l : Together s t}
    (p : Split ρ j δ) (u : Split σ l ε) :
    Split (ρ.prod σ) (tensor_commute j l) (δ+ε) := by
  have a : Within ((ρ.prod σ).onAlgebra (tensor_commute j l).joint)
      (((ρ.onAlgebra j.joint).prod (σ.onAlgebra l.joint)).onAlgebra (rearrange ι γ κ α)) 0 := by
    apply four_tests
    intro A B C D
    rw [State.onAlgebra_mean,Together.test,tensor_test,tensor_test,← mul_kronecker_mul,
      State.prod_mean,State.onAlgebra_mean,arrange,State.prod_mean,State.onAlgebra_mean,
      State.onAlgebra_mean,Together.test,Together.test]
  have b : Within ((((ρ.onAlgebra f).prod (ρ.onAlgebra g)).prod
      ((σ.onAlgebra s).prod (σ.onAlgebra t))).onAlgebra (rearrange ι γ κ α))
      (((ρ.prod σ).onAlgebra (tensorOp f s)).prod ((ρ.prod σ).onAlgebra (tensorOp g t))) 0 := by
    apply four_tests
    intro A B C D
    simp only [State.onAlgebra_mean,arrange,State.prod_mean,tensor_test]
    ring
  unfold Split at p u
  exact ((a.trans ((p.both u).restrict _)).trans b).relax (by linarith)

end Rotation
end Gibbs
