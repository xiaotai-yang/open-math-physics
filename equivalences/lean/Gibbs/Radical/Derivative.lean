import Gibbs.Radical.Gap
import Gibbs.Radical.Endpoint

/-! # The two scalar functions for the drop in entropy under a restriction -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def drop (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (s : ℝ) :=
  ρ.along σ (time s) - (ρ.onAlgebra f).along (σ.onAlgebra f) (time s)

def reading (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ) (s : ℝ) :=
  (read (root σ.mat) Z (path ρ σ s) -
    lifted (root σ.mat) Z f (path (ρ.onAlgebra f) (σ.onAlgebra f) s)) / matHsNorm Z

def signal (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ) (s : ℝ) :=
  weight s * Skew.pair Z (rest ρ σ f (time s)) / matHsNorm Z

def bill (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (s : ℝ) :=
  (ρ.flux σ (time s) - (ρ.onAlgebra f).flux (σ.onAlgebra f) (time s))/(1-time s)

lemma signal_deriv (u : ρ.Faithful) (v : σ.Faithful) (f : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ)
    (h : s ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (reading ρ σ f Z) (signal ρ σ f Z s) s := by
  have a := slope u v (read (root σ.mat) Z) h
  have b := slope (State.onAlgebra_faithful u f) (State.onAlgebra_faithful v f)
    (lifted (root σ.mat) Z f) h
  apply ((a.sub b).div_const _).congr_deriv
  rw [signal,rest,Matrix.mul_sub,Skew.sub,mul_sub,lifted_apply,read_apply,read_apply]

lemma drop_deriv (ρ : State μ) (v : σ.Faithful) (f : Op κ →⋆ₐ[ℂ] Op μ)
    (h : s ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (drop ρ σ f) (-(bill ρ σ f s * speed s)) s := by
  have a := ρ.along_slope σ (ρ.covered_of_faithful σ v) (forward h)
  have z := State.onAlgebra_faithful v f
  have b := (ρ.onAlgebra f).along_slope (σ.onAlgebra f)
    (State.covered_of_faithful _ _ z) (forward h)
  apply ((a.sub b).comp s (derivative _)).congr_deriv
  unfold bill
  ring

end Gibbs.Radical
