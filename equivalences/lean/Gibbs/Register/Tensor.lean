import Gibbs.Patch.Boundary

/-! # Tensoring two independent algebra embeddings -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Register
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

lemma tensor_comp (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν)
    (p : Op γ →⋆ₐ[ℂ] Op ι) (q : Op ω →⋆ₐ[ℂ] Op κ) :
    (tensorOp f g).comp (tensorOp p q) = tensorOp (f.comp p) (g.comp q) := by
  ext X : 1
  induction X using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,i,j]
  | tensor A B => simp only [tensor_test,StarAlgHom.comp_apply]

lemma tensor_commute {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op ν}
    {p : Op γ →⋆ₐ[ℂ] Op μ} {q : Op ω →⋆ₐ[ℂ] Op ν}
    (h : Together f p) (k : Together g q) :
    Together (tensorOp f g) (tensorOp p q) := by
  intro U V
  induction U using tensor_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add A B i j => rw [map_add]; exact i.add_left j
  | tensor A B =>
    induction V using tensor_induction with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | add C D i j => rw [map_add]; exact i.add_right j
    | tensor C D =>
      rw [tensor_test,tensor_test,Commute,SemiconjBy,← mul_kronecker_mul,
        ← mul_kronecker_mul,(h A C).eq,(k B D).eq]

lemma tensor_unit (f : Op ι →⋆ₐ[ℂ] Op μ) {V : Op ι} (v : V ∈ unitary (Op ι)) :
    f V ∈ unitary (Op μ) := by
  constructor
  · rw [← map_star,← map_mul,v.1,map_one]
  · rw [← map_star,← map_mul,v.2,map_one]

lemma tensor_reads (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν)
    {ρ : State μ} {σ : State ν} {η : State ι} {τ : State κ}
    (a : Within (ρ.onAlgebra f) η 0) (b : Within (σ.onAlgebra g) τ 0) :
    Within ((ρ.prod σ).onAlgebra (tensorOp f g)) (η.prod τ) 0 := by
  apply tensor_states
  intro A B
  rw [State.onAlgebra_mean,tensor_test,State.prod_mean,State.prod_mean,← same_tests a,
    ← same_tests b,State.onAlgebra_mean,State.onAlgebra_mean]

end Register
end Gibbs
