import Gibbs.Remote.Tensor
import Gibbs.Remote.Decouple

/-! # The product-test and trace-norm formulations agree on joint systems -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op ι →⋆ₐ[ℂ] Op μ} {g : Op κ →⋆ₐ[ℂ] Op μ}

def Together.joint (h : Together f g) : Op (ι × κ) →⋆ₐ[ℂ] Op μ :=
  { AlgHom.mk'
      { toFun := coupled f g
        map_zero' := coupled_zero f g
        map_one' := by rw [← one_kronecker_one,coupled_tensor,map_one,map_one,mul_one]
        map_add' := coupled_add f g
        map_mul' := h.coupled_mul }
      (coupled_smul f g) with
    map_star' := h.coupled_star }

namespace Together
variable (h : Together f g)

lemma test (X : Op ι) (Y : Op κ) : h.joint (X ⊗ₖ Y) = f X * g Y :=
  coupled_tensor f g X Y

lemma left (X : Op ι) : h.joint (leftOp ι κ X) = f X := by
  have a := h.test X (1 : Op κ)
  rw [map_one,mul_one] at a
  exact a

lemma right (Y : Op κ) : h.joint ((1 : Op ι) ⊗ₖ Y) = g Y := by
  rw [h.test,map_one,one_mul]

lemma reset_prod (ρ : State μ) (σ : State ι) (A : Op (ι × κ)) :
    ρ.mean (reset f σ (h.joint A)) = (σ.prod (ρ.onAlgebra g)).mean A := by
  induction A using tensor_induction with
  | zero => simp [reset]
  | add A B i j =>
    have a : reset f σ (h.joint A + h.joint B) =
        reset f σ (h.joint A) + reset f σ (h.joint B) := by
      simp only [reset,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
    rw [map_add,a,State.mean_add,State.mean_add,i,j]
  | tensor X Y =>
    rw [h.test,reset_product _ _ _ (fun B => (h B Y).symm),
      State.mean_smul,State.prod_mean,State.onAlgebra_mean]

theorem joint_distance {ρ : State μ} {σ : State ι} {δ : ℝ} (p : 0 ≤ δ)
    (a : ∀ A, A.IsHermitian → ProductTest ρ f σ δ (h.joint A)) :
    CkgGap.trNorm ((ρ.onAlgebra h.joint).mat - (σ.prod (ρ.onAlgebra g)).mat) ≤ δ := by
  apply distance_tests
  intro A x k
  rw [State.onAlgebra_mean,← h.reset_prod]
  exact le_trans (a A x) (mul_le_of_le_one_right p ((embed_norm _ _).trans k))

end Together
end Remote
end Gibbs
