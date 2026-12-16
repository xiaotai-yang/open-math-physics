import Gibbs.CompactChange.Doubled

/-! # Canonical marginals under a change of basis labels -/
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

lemma carry {ρ σ ω τ : State μ} (a : Within ρ σ 0) (b : Within ω τ 0)
    (k : Within ρ ω δ) : Within σ τ δ :=
  ((a.symm.trans k).trans b).relax (by linarith)

lemma repeated (x : ι ≃ κ) (f : Op μ →⋆ₐ[ℂ] Op κ) (ρ : State κ)
    [Nonempty μ] :
    Within (doubled (ρ.relabel x) ((renameOp x).comp f)) (doubled ρ f) 0 := by
  apply tensor_states
  intro A B
  rw [doubled_test,doubled_test,State.relabel_eval,StarAlgHom.comp_apply,StarAlgHom.comp_apply]
  change trace ((ρ.eval Real.sqrt).submatrix x x * ((f A).submatrix x x *
    (ρ.eval Real.sqrt).submatrix x x * (f Bᵀ).submatrix x x)) = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv,submatrix_mul_equiv,trace_relabel]

lemma relabel_energy [Nonempty μ] [Nonempty ι] [Nonempty κ] (x : ι ≃ κ)
    {D : Energy ι} {K : Energy κ} (h : D.mat = (K.relabel x).mat)
    {e : Op μ →⋆ₐ[ℂ] Op ι} {f : Op μ →⋆ₐ[ℂ] Op κ} (a : ∀ A, e A = renameOp x (f A)) :
    Within (doubled D.gibbs e) (doubled K.gibbs f) 0 := by
  have v : e = (renameOp x).comp f := by ext A : 1; exact a A
  have m := Energy.gibbs_congr h
  rw [Energy.relabel_gibbs] at m
  have t : Within D.gibbs (K.gibbs.relabel x) 0 :=
    within_of (fun A => by rw [State.mean,State.mean,m])
  rw [v]
  exact ((t.doubled _).trans (repeated x f K.gibbs)).relax (by simp)

end CompactChange
end Gibbs
