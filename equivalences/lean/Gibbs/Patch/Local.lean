import Gibbs.Patch.Geometry
import Gibbs.Patch.Empty

/-! # The two copies separately admit one another as a finite bath -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
namespace Patch
variable {d R r s a k : ℕ} {Λ I S Q T U A B C W X Y : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
variable {D : Energy (Rep H.sites)}

lemma Same.left_copy {q : Q ⊆ H.sites} (h : Same H q D.mat)
    (u : H.sites \ I ⊆ Q) : Single H I D (left H.sites) := by
  refine ⟨register_left,RealForm.left,fun A => ?_⟩
  have c := h (left Q (localOp u A))
  rw [left_local,localOp_trans] at c
  have v := c.add_left ((left_right (localOp (u.trans q) A) (total H.sites H.D)).symm)
  rw [duplicate,sub_add_eq_sub_sub,sub_add_cancel] at v
  exact v

lemma Same.right_copy {q : Q ⊆ H.sites} (h : Same H q D.mat)
    (u : H.sites \ I ⊆ Q) : Single H I D (right H.sites) := by
  refine ⟨register_right,RealForm.right,fun A => ?_⟩
  have c := h (right Q (localOp u A))
  rw [right_local,localOp_trans] at c
  have v := c.add_left (left_right (total H.sites H.D) (localOp (u.trans q) A))
  rw [duplicate,add_comm (left _ _),sub_add_eq_sub_sub,sub_add_cancel] at v
  exact v

lemma both_copies (w : Ready F a k s δ) (p : 0 ≤ δ) (e : 6 ≤ k) (v : H ∈ F)
    (i : I ⊆ H.sites) (y : Small I (a*s))
    (h : Same H (sdiff_subset : H.sites \ I ⊆ H.sites) D.mat) :
    Joint H (joined D left_right) (sdiff_subset : H.sites \ hood H.sites I (9*s) ⊆ H.sites)
      (pairError δ) := by
  have l := h.left_copy (I := I) (Subset.refl _)
  have r := h.right_copy (I := I) (Subset.refl _)
  rcases I.eq_empty_or_nonempty with x|x
  · exact outside_pair left_right l r (empty_case x p).1 (empty_case x p).2
  exact w.joint e v i x y left_right l r

end Patch
end Gibbs
