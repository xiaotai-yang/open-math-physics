import Gibbs.Register.Fresh

/-! # Adding space for a fresh layer -/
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

variable {η : State ν} {U : Op (μ × ν)} {F : State μ → State μ}

lemma mount_fixed (f : Op ι →⋆ₐ[ℂ] Op ν) (g : Op κ →⋆ₐ[ℂ] Op ν) (h : Together f g)
    (V : Op (μ × ι)) : Fixed ((rightOp μ ν).comp g) (mount μ f V) := by
  intro Y
  induction V using tensor_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add A B i j => rw [map_add];exact i.add_left j
  | tensor A B =>
    rw [StarAlgHom.comp_apply,mount_test,right_test,Commute,SemiconjBy,← mul_kronecker_mul,
      ← mul_kronecker_mul,one_mul,mul_one,(h B Y).eq]

lemma lr (ν κ : Type) [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ] :
    Together (leftOp ν κ) (rightOp ν κ) := by
  intro X Y
  rw [left_test,right_test,Commute,SemiconjBy,← mul_kronecker_mul,← mul_kronecker_mul,
    one_mul,mul_one,one_mul,mul_one]

lemma read_left (ρ : State μ) (σ : State ν) (τ : State κ) (X : Op (μ × ν)) :
    (ρ.prod (σ.prod τ)).mean (mount μ (leftOp _ _) X) = (ρ.prod σ).mean X := by
  induction X using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,State.mean_add,State.mean_add,i,j]
  | tensor A B =>
    rw [mount_test,left_test,State.prod_mean,State.prod_mean,State.prod_mean,
      State.mean_one,mul_one]

lemma Implements.expand (h : Implements η U F) (τ : State κ) :
    Implements (η.prod τ) (mount μ (leftOp _ _) U) F := by
  intro ρ A
  rw [← h,← read_left ρ η τ,← back_map,mount_left]

lemma unused_next {τ : State κ} (p : Alignment.Pure τ) (η : State ν) (U : Op (μ × ν)) :
    Unused (η.prod τ) (mount μ (leftOp _ _) U) (rightOp _ _) := by
  refine ⟨⟨τ,p,within_of ?_⟩,mount_fixed _ _ (lr _ _) _⟩
  intro A
  rw [State.onAlgebra_mean,right_test,State.prod_mean,State.mean_one,one_mul]

def stack (V : Op (μ × κ)) (U : Op (μ × ν)) :=
  mount μ (rightOp ν κ) V * mount μ (leftOp ν κ) U

lemma Implements.stack {τ : State κ} {V : Op (μ × κ)} {G : State μ → State μ}
    (h : Implements η U F) (u : U ∈ unitary _) (k : Implements τ V G)
    (p : Alignment.Pure τ) : Implements (η.prod τ) (Register.stack V U) (G ∘ F) := by
  intro ρ A
  have a := (h.expand τ).fresh (rightOp _ _) (StarAlgHom.id ℂ (Op κ)) 1 τ
    (unused_next p η U) (tensor_unit _ u) (fun Y => ⟨Y,(back_one _).symm⟩)
    (fun Y => by rw [back_one,right_test,State.prod_mean,State.mean_one,one_mul]; rfl)
    ρ (back V (leftOp _ _ A))
  rw [← back_map,mount_left,map_one,back_one,show mount μ (StarAlgHom.id ℂ (Op κ)) =
    StarAlgHom.id ℂ (Op (μ × κ)) from tensor_id] at a
  rw [Register.stack,back_mul,Function.comp_apply,← k]
  exact a

end Register
end Gibbs
