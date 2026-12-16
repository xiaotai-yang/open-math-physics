import Gibbs.Remote.JointAlgebra
import Gibbs.Double.Pairs

/-! # Grouping physical and purifying registers by region -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ν : Type*} [Fintype ν] [DecidableEq ν]
  {δ ε : ℝ}

def rightOp (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    Op κ →⋆ₐ[ℂ] Op (ι × κ) :=
  (renameOp (Equiv.prodComm ι κ)).comp (leftOp κ ι)

lemma right_test (A : Op κ) : rightOp ι κ A = (1 : Op ι) ⊗ₖ A := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  exact mul_comm (A i j) ((1 : Op ι) x y)

lemma left_test (A : Op ι) : leftOp ι κ A = A ⊗ₖ (1 : Op κ) := rfl

lemma same_pair (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν) :
    Together ((leftOp μ ν).comp f) ((rightOp μ ν).comp g) := by
  intro X Y
  rw [Commute,SemiconjBy,StarAlgHom.comp_apply,StarAlgHom.comp_apply,
    left_test,right_test,← mul_kronecker_mul,← mul_kronecker_mul,
    one_mul,one_mul,mul_one,mul_one]

def tensorOp (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν) :=
  (same_pair f g).joint

lemma tensor_test (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ν)
    (X : Op ι) (Y : Op κ) : tensorOp f g (X ⊗ₖ Y) = f X ⊗ₖ g Y := by
  rw [tensorOp,Together.test,StarAlgHom.comp_apply,StarAlgHom.comp_apply,
    left_test,right_test,← mul_kronecker_mul,mul_one,one_mul]

def shuffle (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :=
  renameOp (Equiv.prodProdProdComm ι κ ι κ)

lemma shuffle_test (A C : Op ι) (B D : Op κ) :
    shuffle ι κ ((A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D)) = (A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D) := by
  ext x y : 1
  exact mul_mul_mul_comm (A x.1.1 y.1.1) (C x.2.1 y.2.1)
    (B x.1.2 y.1.2) (D x.2.2 y.2.2)

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
lemma trans_tensor (A : Op ι) (B : Op κ) : (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

lemma prod_sqrt (ρ : State μ) (σ : State ν) :
    (ρ.prod σ).eval Real.sqrt = ρ.eval Real.sqrt ⊗ₖ σ.eval Real.sqrt := by
  simp only [State.prod, State.eval,conjTranspose_kronecker,mul_kronecker_mul,
    diagonal_kronecker_diagonal,← Complex.ofReal_mul,Real.sqrt_mul (ρ.pos _)]

lemma tensor_states {ρ σ : State (μ × ν)}
    (h : ∀ X : Op μ, ∀ Y : Op ν, ρ.mean (X ⊗ₖ Y) = σ.mean (X ⊗ₖ Y)) :
    Within ρ σ 0 := by
  apply within_of
  intro A
  induction A using tensor_induction with
  | zero => simp
  | add A B i j => rw [State.mean_add,State.mean_add,i,j]
  | tensor X Y => exact h X Y

end Double
end Gibbs
