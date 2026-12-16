import Gibbs.Alignment.Canonical
import Gibbs.Remote.Local

/-! # Real inclusions and both copies of the physical observable algebra -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
namespace Alignment
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {f : Op ι →⋆ₐ[ℂ] Op μ}

def RealForm (f : Op ι →⋆ₐ[ℂ] Op μ) := ∀ X, f Xᵀ = (f X)ᵀ

lemma RealForm.left : RealForm (leftOp ι μ) := by
  intro X
  rw [left_test,left_test,trans_tensor,transpose_one]

lemma RealForm.right : RealForm (rightOp ι μ) := by
  intro X
  rw [right_test,right_test,trans_tensor,transpose_one]

lemma RealForm.rename (p : μ ≃ ι) : RealForm (renameOp p) := fun _ => rfl

lemma RealForm.comp {g : Op κ →⋆ₐ[ℂ] Op ι} (u : RealForm f) (v : RealForm g) :
    RealForm (f.comp g) := by
  intro X
  rw [StarAlgHom.comp_apply,StarAlgHom.comp_apply,v,u]

lemma RealForm.localOp {d : ℕ} {I Λ : Region d} (i : I ⊆ Λ) :
    RealForm (Gibbs.localOp i) := (rename (split i)).comp left

lemma RealForm.view {d : ℕ} {I Λ : Region d} (i : I ⊆ Λ) (m : ℕ) :
    RealForm (Contraction.view m i) := left.comp (localOp i)

lemma RealForm.together {g : Op κ →⋆ₐ[ℂ] Op μ} (u : RealForm f) (v : RealForm g)
    (h : Together f g) : RealForm h.joint := by
  intro X
  induction X using tensor_induction with
  | zero => simp
  | add A B i j => rw [transpose_add,map_add,map_add,i,j,transpose_add]
  | tensor A B =>
    rw [trans_tensor,Together.test,Together.test,(h A B).eq,transpose_mul,u,v]

abbrev both (f : Op ι →⋆ₐ[ℂ] Op μ) := tensorOp f f

lemma both_comp (f : Op ι →⋆ₐ[ℂ] Op μ) (g : Op κ →⋆ₐ[ℂ] Op ι) :
    both (f.comp g) = (both f).comp (both g) := by
  ext X : 1
  induction X using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,map_add,i,j]
  | tensor A B => simp only [both,tensor_test,StarAlgHom.comp_apply]

lemma RealForm.both_mean [Nonempty μ] [Nonempty ι] (u : RealForm f)
    (ρ : State μ) (A : Op (ι × ι)) :
    (purification ρ).mean (both f A) = (doubled ρ f).mean A := by
  induction A using tensor_induction with
  | zero => simp
  | add A B i j => rw [map_add,State.mean_add,State.mean_add,i,j]
  | tensor A B =>
    rw [purification,both,tensor_test,doubled_test,doubled_test,u]
    rfl

lemma Both.commutes {g : Op κ →⋆ₐ[ℂ] Op μ} (h : Together f g) :
    Together (both f) (both g) := by
  intro A Z
  induction A using tensor_induction with
  | zero => rw [map_zero];exact Commute.zero_left _
  | add A B i j => rw [map_add];exact i.add_left j
  | tensor A B =>
    induction Z using tensor_induction with
    | zero => rw [map_zero];exact Commute.zero_right _
    | add C D i j => rw [map_add];exact i.add_right j
    | tensor C D =>
      rw [both,both,tensor_test,tensor_test,Commute,SemiconjBy,← mul_kronecker_mul,
        ← mul_kronecker_mul,(h A C).eq,(h B D).eq]

end Alignment
end Gibbs
