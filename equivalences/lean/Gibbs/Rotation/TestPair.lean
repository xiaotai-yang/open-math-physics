import Gibbs.Rotation.Product

/-! # Read one pair of bounded tests on smaller subsystems -/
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

lemma Split.narrow {j : Together f g} (p : Split ρ j δ)
    {t : Op γ →⋆ₐ[ℂ] Op μ} (a : Op γ →⋆ₐ[ℂ] Op κ)
    (q : g.comp a = t) (u : Together f t) : Split ρ u δ := by
  subst t
  let h := tensorOp (StarAlgHom.id ℂ (Op ι)) a
  have w : Within (ρ.onAlgebra u.joint) ((ρ.onAlgebra j.joint).onAlgebra h) 0 := by
    apply tensor_states
    intro A B
    simp only [h,State.onAlgebra_mean,Together.test,tensor_test,StarAlgHom.comp_apply]
    rfl
  have y : Within (((ρ.onAlgebra f).prod (ρ.onAlgebra g)).onAlgebra h)
      ((ρ.onAlgebra f).prod (ρ.onAlgebra (g.comp a))) 0 := by
    apply tensor_states
    intro A B
    simp only [h,State.onAlgebra_mean,tensor_test,State.prod_mean,StarAlgHom.comp_apply]
    rfl
  unfold Split at p
  exact ((w.trans (p.restrict h)).trans y).relax (by linarith)

lemma Split.bound {j : Together f g} (p : Split ρ j δ)
    {A : Op ι} {B : Op κ} (k : ‖A‖ ≤ 1) (l : ‖B‖ ≤ 1) :
    ‖ρ.mean (f A * g B) - ρ.mean (f A) * ρ.mean (g B)‖ ≤ δ := by
  have b : ‖A ⊗ₖ B‖ ≤ 1 := by
    have h : (leftOp ι κ A) * (rightOp ι κ B) = A ⊗ₖ B := by
      rw [left_test,right_test,← mul_kronecker_mul,mul_one,one_mul]
    rw [← h]
    exact (norm_mul_le _ _).trans
      (mul_le_one₀ ((embed_norm _ _).trans k) (norm_nonneg _) ((embed_norm _ _).trans l))
  unfold Split at p
  have u := (p.tests (A ⊗ₖ B)).trans (mul_le_of_le_one_right p.nonneg b)
  rwa [State.onAlgebra_mean,Together.test,State.prod_mean,State.onAlgebra_mean,
    State.onAlgebra_mean] at u

end Rotation
end Gibbs
