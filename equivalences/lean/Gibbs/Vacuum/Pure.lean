import Gibbs.Vacuum.Projector

/-! # The vacuum projector for disjoint registers is the product of their projectors -/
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
namespace Register
namespace Vacuum
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

variable {ρ : State μ} {σ : State ι} {τ : State κ}
  {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}

lemma identified (w : μ ≃ ι) (q : Alignment.Pure ρ) (p : Alignment.Pure σ) (a : Within (ρ.onAlgebra f) σ 0) :
    f σ.mat = ρ.mat := by
  have m := same_tests a σ.mat
  rw [State.onAlgebra_mean,hit p] at m
  have h := (proj p).embed f
  have b : f σ.mat * ρ.mat * f σ.mat = ρ.mat := by
    apply trace_identifies
    intro A
    have v := insert_projection h m A
    rw [State.mean,State.mean,← Matrix.mul_assoc,← Matrix.mul_assoc,
      trace_mul_comm _ (f σ.mat)] at v
    simpa only [Matrix.mul_assoc] using v
  letI := ρ.has_index
  letI := σ.has_index
  obtain ⟨X,t⟩ := onto f w ρ.mat
  have k := same_tests a X
  rw [State.onAlgebra_mean,t] at k
  have r : f σ.mat * ρ.mat * f σ.mat = ρ.mean ρ.mat • f σ.mat := by
    calc
      _ = f (σ.mat*X*σ.mat) := by rw [map_mul,map_mul,t]
      _ = _ := by rw [p.collapse,map_smul,← k]
  simpa only [hit q,one_smul] using r.symm.trans b

lemma split_vacuum (j : Together f g) (w : μ ≃ ι × κ)
    (q : Alignment.Pure ρ) (p : Alignment.Pure σ) (r : Alignment.Pure τ)
    (a : Within (ρ.onAlgebra f) σ 0) (b : Within (ρ.onAlgebra g) τ 0) :
    ρ.mat = f σ.mat * g τ.mat := by
  have e : Within (ρ.onAlgebra j.joint) (σ.prod τ) 0 := by
    apply tensor_states
    intro X Y
    rw [State.onAlgebra_mean,Together.test,State.prod_mean,
      pure_factor r b (fun Z => j X Z),← same_tests a,State.onAlgebra_mean]
  rw [← identified w q (product_pure p r) e,State.prod_mat,Together.test]

end Vacuum
end Register
end Gibbs
