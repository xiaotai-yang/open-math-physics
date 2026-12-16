import Gibbs.Double.Tensor
import Gibbs.Remote.Product

/-! # Disconnected physical subsystems as tensor products -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

lemma separated (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T) :
    Together (localOp i) (localOp t) := localOp_disjoint _ _ h

lemma split_tensor (i : I ⊆ U) (X : Op (Bits I)) (Y : Op (Bits (U \ I))) :
    renameOp (split i) (X ⊗ₖ Y) =
    localOp i X * localOp (sdiff_subset : U \ I ⊆ U) Y := by
  rw [localOp_complement i,localOp,onFactor_apply,submatrix_mul_equiv,
    ← mul_kronecker_mul,mul_one,one_mul]
  rfl

lemma split_joint (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T) (u : U ⊆ Λ)
    (a : I ⊆ U) (b : T = U \ I) :
    ∃ p : Bits U ≃ Bits I × Bits T, ∀ A, (separated i t h).joint A = localOp u (renameOp p A) := by
  subst T
  refine ⟨split a,fun A => ?_⟩
  induction A using tensor_induction with
  | zero => simp
  | add A B x y => rw [map_add,map_add,map_add,x,y]
  | tensor X Y =>
    rw [Together.test,split_tensor,map_mul,localOp_trans,localOp_trans]

lemma disjoint_rest (I T : Region d) (h : Disjoint I T) : T = (I ∪ T) \ I := by
  ext x
  simp only [mem_sdiff,mem_union]
  exact ⟨fun u => ⟨Or.inr u,fun v => disjoint_left.mp h v u⟩,fun k => k.1.resolve_left k.2⟩

lemma union_frame (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T) :
    Frame (union_subset i t) (StarAlgHom.id ℂ (Op (Bits Λ))) (separated i t h).joint := by
  let u := union_subset i t
  obtain ⟨p,k⟩ := split_joint i t h u subset_union_left (disjoint_rest I T h)
  constructor
  · refine ⟨renameOp p.symm,fun Z => ?_⟩
    rw [k]
    have y : renameOp p (renameOp p.symm Z) = Z := by
      ext x y : 1
      exact congrArg₂ Z (p.symm_apply_apply x) (p.symm_apply_apply y)
    rw [y]
    rfl
  · intro B b W
    rw [k]
    exact (basic_frame u (StarAlgHom.id ℂ (Op (Bits Λ)))).remote B b _

lemma joint_sub (i : I ⊆ Q) (t : T ⊆ S) (q : Q ⊆ Λ) (s : S ⊆ Λ)
    (h : Disjoint Q S) :
    (separated q s h).joint.comp (tensorOp (localOp i) (localOp t)) =
    (separated (i.trans q) (t.trans s) (h.mono i t)).joint := by
  ext X : 1
  induction X using tensor_induction with
  | zero => rw [map_zero,map_zero]
  | add A B x y => rw [map_add,map_add,x,y]
  | tensor X Y =>
    rw [StarAlgHom.comp_apply,tensor_test,Together.test,Together.test,localOp_trans,localOp_trans]

end Double
end Gibbs
