import JointAreaLaws.Layers.Join

/-! Conditional information adds for independent systems laid on top of one another. Each of the four entropies uses the same set of physical sites in both layers. -/
noncomputable section
namespace JointAreaLaws.Layers
open Real Finset Gibbs Matrix CkgGap Equiv Plane Cells Overlap
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {w : ℕ} {b c : ℝ}

namespace Sheet
variable (A B : Sheet w) (ρ : State A.Conf) (σ : State B.Conf)

def splitPair (Z : Area w) : A.Conf × B.Conf ≃
    (A.box.Basis Z × B.box.Basis Z) × (A.box.Basis Zᶜ × B.box.Basis Zᶜ) :=
  (prodCongr (A.box.split Z).symm (B.box.split Z).symm).trans (prodProdProdComm _ _ _ _)

theorem marginal (Z : Area w) :
    (left ((ρ.prod σ).relabel (A.splitPair B Z).symm)).mat =
      ((A.box.reduce ρ Z).prod (B.box.reduce σ Z)).mat := by
  rw [left_mat,State.relabel_mat,State.prod_mat,State.prod_mat,
    Box.reduce,Box.reduce,left_mat,left_mat,Box.onCut,Box.onCut,
    State.relabel_mat,State.relabel_mat]
  ext x y
  simp only [matPtrace2,Fintype.sum_prod_type,submatrix_apply,kroneckerMap_apply,
    Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm];rfl

theorem entropy (Z : Area w) :
    (A.join B).box.regionEntropy ((ρ.prod σ).relabel (A.pack B).symm) Z =
      A.box.regionEntropy ρ Z + B.box.regionEntropy σ Z := by
  rw [region_eq _ _ _ (A.splitPair B Z) (fun x y => ?_) (fun x y => ?_),
    S_congr (marginal A B ρ σ Z),S_prod]
  · rfl
  · rw [agree,Box.agree_iff,Box.agree_iff,Prod.ext_iff];rfl
  rw [agree,Prod.ext_iff]
  exact and_congr (Box.agree_out (Λ := A.box) (A := Z)) (Box.agree_out (Λ := B.box) (A := Z))

theorem cmi (X Y : Area w) :
    (A.join B).box.cmi ((ρ.prod σ).relabel (A.pack B).symm) X Y =
      A.box.cmi ρ X Y + B.box.cmi σ X Y := by
  unfold Box.cmi
  rw [entropy,entropy,entropy,S_relabel,S_prod]
  rw [add_add_add_comm,add_sub_add_comm,add_sub_add_comm];rfl
end Sheet


end JointAreaLaws.Layers
