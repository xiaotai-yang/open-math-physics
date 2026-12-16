import Gibbs.Register.Mount
import Gibbs.Register.Factor

/-! # An unused auxiliary can be initialized just before its gate -/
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
variable {μ κ ι ν γ ω : Type} [Fintype μ] [DecidableEq μ]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype ω] [DecidableEq ω]

def Implements (η : State ν) (U : Op (μ × ν)) (F : State μ → State μ) :=
  ∀ ρ : State μ, ∀ A : Op μ, (ρ.prod η).mean (back U (leftOp _ _ A)) = (F ρ).mean A

variable {η : State ν} {U : Op (μ × ν)} {F : State μ → State μ}

lemma Implements.identity (η : State ν) :
    Implements η (1 : Op (μ × ν)) id := by
  intro ρ A
  rw [back_one,left_test,State.prod_mean,State.mean_one,mul_one]
  rfl

structure Unused (η : State ν) (U : Op (μ × ν)) (j : Op γ →⋆ₐ[ℂ] Op ν) : Prop where
  pure : ∃ σ : State γ, Alignment.Pure σ ∧ Within (η.onAlgebra j) σ 0
  fixed : Fixed ((rightOp μ ν).comp j) U

variable {j : Op γ →⋆ₐ[ℂ] Op ν}

lemma Unused.read (a : Unused η U j) (u : U ∈ unitary _)
    (ρ : State μ) (A : Op μ) (Y : Op γ) :
    (ρ.prod η).mean (back U (A ⊗ₖ j Y)) =
      (ρ.prod η).mean (back U (leftOp _ _ A)) * η.mean (j Y) := by
  obtain ⟨σ,p,v⟩ := a.pure
  have c : Within (((ρ.prod η).conjBy u).onAlgebra ((rightOp μ ν).comp j)) σ 0 := by
    apply within_of
    intro Z
    rw [State.onAlgebra_mean,state_mean]
    change (ρ.prod η).mean (back U (((rightOp μ ν).comp j) Z)) = _
    rw [back_fixed u (a.fixed Z),StarAlgHom.comp_apply,right_test,State.prod_mean,
      State.mean_one,one_mul,← same_tests v,State.onAlgebra_mean]
  have k : Fixed ((rightOp μ ν).comp j) (leftOp μ ν A) := by
    intro Z
    rw [StarAlgHom.comp_apply,Commute,SemiconjBy,left_test,right_test,
      ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,one_mul,mul_one]
  have t := pure_factor p c k Y
  rw [StarAlgHom.comp_apply,left_right,state_mean,state_mean,← same_tests v,
    State.onAlgebra_mean] at t
  exact t

lemma Implements.fresh (h : Implements η U F)
    (g : Op ι →⋆ₐ[ℂ] Op ν) (f : Op ι →⋆ₐ[ℂ] Op κ)
    (V : Op ν) (τ : State κ)
    (a : Unused η U j) (u : U ∈ unitary _)
    (b : ∀ Y, ∃ Z, j Z = back V (g Y))
    (k : ∀ Y, η.mean (back V (g Y)) = τ.mean (f Y))
    (ρ : State μ) (A : Op (μ × ι)) :
    (ρ.prod η).mean (back U (back (rightOp μ ν V) (mount μ g A))) =
      ((F ρ).prod τ).mean (mount μ f A) := by
  induction A using tensor_induction with
  | zero => simp [back]
  | add A B i j =>
    simp only [map_add,back,Matrix.mul_add,Matrix.add_mul,State.mean_add] at i j ⊢
    rw [i,j]
  | tensor A B =>
    obtain ⟨Z,w⟩ := b B
    rw [mount_test,mount_test,back_tensor,State.prod_mean,← k B,← w,a.read u,h]

end Register
end Gibbs
