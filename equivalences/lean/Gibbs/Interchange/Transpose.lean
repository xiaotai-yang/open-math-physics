import Gibbs.Refinement.Truncation
import Gibbs.Patch.Permutation

/-! # Exchange just the two data registers -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Interchange
open Rotation Register Purity Alignment Recovery Remote Refinement

variable {μ κ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]
  {A B : Op μ} {W V : Op (μ × κ)} {X : Op (μ × μ × κ)} {a b c C ε δ : ℝ}


def interchange (μ κ : Type) : μ × μ × κ ≃ μ × μ × κ where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def transposer (μ κ : Type) [DecidableEq μ] [DecidableEq κ] :=
  Patch.perm (interchange μ κ)

lemma trans_unit : transposer μ κ ∈ unitary (Op (μ × μ × κ)) :=
  Patch.perm_unitary _

omit [Fintype μ] [Fintype κ] in
lemma trans_herm : (transposer μ κ)ᴴ = transposer μ κ := by
  unfold transposer
  rw [Patch.perm_adjoint,Patch.perm]
  ext ⟨a,b,c⟩ ⟨e,f,g⟩ : 1
  simp only [submatrix_apply,Equiv.refl_apply,interchange,Equiv.coe_fn_mk,one_apply,
    Prod.mk.injEq,and_left_comm]

lemma exchange (A B : Op μ) (Y : Op κ) :
    act (transposer μ κ) (A ⊗ₖ (B ⊗ₖ Y)) = B ⊗ₖ (A ⊗ₖ Y) := by
  rw [Rotation.act,transposer,Patch.permute]
  ext ⟨a,b,c⟩ ⟨e,f,g⟩ : 1
  exact mul_left_comm (A b f) (B a e) (Y c g)

end Gibbs.Interchange
