import Gibbs.Double.Marginals
import Gibbs.Double.Physical

/-! # Two window comparisons for the original Hamiltonian -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

def cost (H : Sample d) (I : Region d) (R : ℕ) (J : ℝ) (s : ℕ) :=
  windowConstant d R J * (1 + cutMass H.sites I H.D) * exp (-windowRate d R J * s)

lemma plain_window (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ Q) (q : Q ⊆ H.sites)
    (x : I.Nonempty) (p : hood H.sites I s ⊆ Q) :
    windowGap H.target (localOp i) (localOp q) ≤ cost H I R J s := by
  let id := StarAlgHom.id ℂ (Op H.Space)
  have a : Frame (i.trans q) id ((localOp q).comp (localOp i)) := by
    rw [local_comp]
    exact basic_frame _ _
  have l : Frame q id (localOp q) := basic_frame _ _
  apply lattice_window a l x p H.herm (b.range H v) b.nonneg
    (b.incident H v) (D := H.energy) (A := 0) (V := 0) isHermitian_zero isHermitian_zero
    (fun _ => Commute.zero_left _)
  rw [map_zero,map_zero,add_zero,add_zero,H.energy_mat]
  rfl

lemma joint_window (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ Q) (t : T ⊆ S)
    (q : Q ⊆ H.sites) (u : S ⊆ H.sites) (h : Disjoint Q S)
    (x : I.Nonempty) (p : hood H.sites (I ∪ T) s ⊆ Q ∪ S) :
    windowGap H.target (tensorOp (localOp i) (localOp t)) (separated q u h).joint ≤
      cost H (I ∪ T) R J s := by
  let id := StarAlgHom.id ℂ (Op H.Space)
  have a : Frame (union_subset (i.trans q) (t.trans u)) id
      ((separated q u h).joint.comp (tensorOp (localOp i) (localOp t))) := by
    rw [joint_sub i t q u h]
    exact union_frame _ _ (h.mono i t)
  apply lattice_window a (union_frame q u h) x.inl p H.herm (b.range H v) b.nonneg
    (b.incident H v) (D := H.energy) (A := 0) (V := 0) isHermitian_zero isHermitian_zero
    (fun _ => Commute.zero_left _)
  rw [map_zero,map_zero,add_zero,add_zero,H.energy_mat]
  rfl

lemma joint_decoupling (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ Q) (t : T ⊆ S)
    (q : Q ⊆ H.sites) (u : S ⊆ H.sites) (h : Disjoint Q S)
    (x : I.Nonempty) (p : hood H.sites (I ∪ T) s ⊆ Q ∪ S)
    (k : Within (H.target.onAlgebra (separated q u h).joint)
      ((reduce q H.target).prod (H.target.onAlgebra (localOp u))) δ) :
    Within (paired H.target (separated (i.trans q) (t.trans u) (h.mono i t)))
      ((doubled H.target (localOp (i.trans q))).prod (doubled H.target (localOp (t.trans u))))
      (3*(cost H (I ∪ T) R J s + 2*sqrt δ)) := by
  have z := from_product _ _ _ _ _ _ (joint_window b v i t q u h x p) k
  rw [joint_sub i t q u h] at z
  exact marginals z (paired_left _ _) (paired_right _ _)

end Double
end Gibbs
