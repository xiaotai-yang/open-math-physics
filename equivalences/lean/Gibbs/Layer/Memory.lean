import Gibbs.Layer.Sampler
import Gibbs.Double.Tensor

/-! # Keep the finite memory next to the original spins -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
variable {D : Energy μ} {E : Energy κ} {f : Op μ →⋆ₐ[ℂ] Op κ} {P : Op μ}

def attach (e : μ ≃ κ × ν) (ι : Type) : μ × ι ≃ (κ × ι) × ν where
  toFun x := (( (e x.1).1,x.2),(e x.1).2)
  invFun y := (e.symm (y.1.1,y.2),y.1.2)
  left_inv x := by
    change (e.symm (e x.1),x.2) = x
    rw [Equiv.symm_apply_apply]
  right_inv y := by simp

lemma tensor (e : μ ≃ κ × ν) (A : Op κ) (B : Op ι) :
    onFactor (attach e ι) (A ⊗ₖ B) = onFactor e A ⊗ₖ B := by
  ext x y : 1
  simp only [onFactor_apply,attach,Equiv.coe_fn_mk,submatrix_apply,kroneckerMap_apply]
  exact mul_right_comm _ _ _

def liftOp (i : Λ.map φ ⊆ Q) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  onFactor (attach (order i) κ)

lemma lift_tensor (i : Λ.map φ ⊆ Q) (A : Op (Bits Λ)) (B : Op κ) :
    liftOp i κ (A ⊗ₖ B) = put i A ⊗ₖ B := tensor _ _ _

theorem Copy.amplified (h : Copy H K φ) (X : Op (H.Space × κ)) :
    liftOp h.incl κ (amplify H.sampler κ X) =
      amplify K.sampler κ (liftOp h.incl κ X) := by
  induction X using Remote.tensor_induction with
  | zero => simp
  | add A B a b => simp only [map_add,a,b]
  | tensor A B => rw [amplify_tensor,lift_tensor,lift_tensor,amplify_tensor,h.sampler]


end Gibbs.Layer
