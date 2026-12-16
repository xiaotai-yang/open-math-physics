import Gibbs.CompactChange.Register

/-! # Restriction of a product bound with an unchanged left factor -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace CompactChange
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ν : Type*} [Fintype ν] [DecidableEq ν] {δ ε : ℝ}

lemma shrink_right {ω : State (μ × ν)} {σ : State μ} {τ : State ν}
    (g : Op κ →⋆ₐ[ℂ] Op ν) (v : Within ω (σ.prod τ) δ) :
    Within (ω.onAlgebra (tensorOp (StarAlgHom.id ℂ (Op μ)) g))
      (σ.prod (τ.onAlgebra g)) δ := by
  have h := v.restrict (tensorOp (StarAlgHom.id ℂ (Op μ)) g)
  apply carry (Within.refl _) _ h
  apply tensor_states
  intro A B
  rw [State.onAlgebra_mean,tensor_test,id_embed,State.prod_mean,State.prod_mean,
    State.onAlgebra_mean]

lemma decouple_pair {ω : State (μ × ν)} {σ : State ι} {τ : State κ}
    (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν)
    (v : Within (ω.onAlgebra (levels ν f)) (σ.prod (ω.onAlgebra (rightOp μ ν))) δ)
    (k : Within ((ω.onAlgebra (rightOp μ ν)).onAlgebra g) τ ε) :
    Within (ω.onAlgebra (tensorOp f g)) (σ.prod τ) (δ+ε) := by
  have h := shrink_right g v
  have y : Within (ω.onAlgebra (tensorOp f g)) (σ.prod
      ((ω.onAlgebra (rightOp μ ν)).onAlgebra g)) δ := by
    refine carry ?_ (Within.refl _) h
    apply tensor_states
    intro A B
    rw [State.onAlgebra_mean,State.onAlgebra_mean,State.onAlgebra_mean,
      tensor_test,levels_tensor,tensor_test,id_embed]
  exact y.trans (((Within.refl σ).both k).relax (zero_add ε).le)

lemma nested {ρ σ : State μ} (f : Op ι →⋆ₐ[ℂ] Op μ)
    (g : Op κ →⋆ₐ[ℂ] Op ι) (t : Within (ρ.onAlgebra f) (σ.onAlgebra f) δ) :
    Within (ρ.onAlgebra (f.comp g)) (σ.onAlgebra (f.comp g)) δ := by
  have a := t.restrict g
  rw [Within,← State.tests_iff] at a ⊢
  simpa only [State.onAlgebra_mean,StarAlgHom.comp_apply] using a

end CompactChange
end Gibbs
