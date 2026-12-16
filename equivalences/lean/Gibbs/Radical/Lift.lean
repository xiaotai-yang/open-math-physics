import Gibbs.Radical.Controlled

/-! # Loss of relative entropy controls one square-root approximation -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def liftedRoot (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) :=
  root σ.mat * f (path (ρ.onAlgebra f) (σ.onAlgebra f) 1)

def dropCost (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) :=
  ρ.entropy σ - (ρ.onAlgebra f).entropy (σ.onAlgebra f)

lemma drop_total (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    drop ρ σ f 0 - drop ρ σ f 1 = dropCost ρ σ f := by
  rw [drop,drop,time_zero,time_one,State.along_zero,State.along_zero,
    State.along_one,State.along_one,sub_self,sub_zero,dropCost]

lemma start_zero (ρ : State μ) (v : σ.Faithful) (f : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ) :
    reading ρ σ f Z 0 = 0 := by
  rw [reading,start ρ v,start _ (State.onAlgebra_faithful v f),map_zero,map_zero,sub_self,zero_div]

omit [DecidableEq μ] in
lemma own (Z : Op μ) : Skew.pair Z Z / matHsNorm Z = matHsNorm Z := by
  rw [show Skew.pair Z Z = matHsNorm Z ^ 2 by rw [matHsNorm_sq];rfl,sq]
  by_cases t : matHsNorm Z = 0
  · simp [t]
  exact mul_div_cancel_right₀ _ t

theorem recover (u : ρ.Faithful) (v : σ.Faithful) (m : Half ρ σ)
    (f : Op κ →⋆ₐ[ℂ] Op μ) (e : 0 < ε) (h : ε ≤ 1/2) :
    matHsNorm (root ρ.mat - liftedRoot ρ σ f) ≤ 17*ε+2/ε^2*dropCost ρ σ f := by
  have z := (control u v m f (root ρ.mat - liftedRoot ρ σ f)).endpoint e h
  rw [drop_total,start_zero _ v,sub_zero,reading,read_apply,lifted_apply,
    read_apply,finish u v,← Skew.sub] at z
  change Skew.pair (root ρ.mat - liftedRoot ρ σ f) (root ρ.mat - liftedRoot ρ σ f) /
    matHsNorm (root ρ.mat - liftedRoot ρ σ f) ≤ _ at z
  rwa [own] at z

lemma root_norm (ρ : State μ) : matHsNorm (root ρ.mat) = 1 := by
  have h := trace_mass ρ.psd
  rw [ρ.trace_mat,Complex.one_re] at h
  nlinarith [matHsNorm_nonneg (root ρ.mat)]

lemma lifted_norm (u : ρ.Faithful) (v : σ.Faithful) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    matHsNorm (liftedRoot ρ σ f) = 1 := by
  rw [liftedRoot,isometry,finish (State.onAlgebra_faithful u f)
    (State.onAlgebra_faithful v f),root_norm]

end Gibbs.Radical
