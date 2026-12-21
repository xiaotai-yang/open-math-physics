import JointAreaLaws.Merge.Parts

/-! The open-chain join. Only the final coupling of the left child is restored. A zero edge is harmless even when cyclic successors differ. -/
noncomputable section
namespace JointAreaLaws.Merge
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Cells Field Step Segment
variable {I J K X Y Z : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {e : (J ⊕ K) ≃ I} {b : ℝ}
    {H : Line I X Y Z} {L : Line J X Y Z} {R : Line K X Y Z}

def edgeAt (H : Line I X Y Z) (i : I) :=
  (lay X H.p).comp (Segment.factor i (Z × Y))

theorem bonds_sum (H : Line I X Y Z) :
    bonds X H.p H.edge = ∑ i,edgeAt H i (H.edge i) := by
  simp only [bonds,map_sum,edgeAt,StarAlgHom.comp_apply,Segment.factor_eq]

theorem transport (H : Line I X Y Z) (L : Line J X Y Z) (f : J → I)
    (F : Op (J → X × Y × Z) →⋆ₐ[ℂ] Op (I → X × Y × Z))
    (hf : ∀ j A,F (oneFactor j A) = oneFactor (f j) A)
    (j : J) (hj : H.p (f j) = f (L.p j)) (M : Op (Z × Y)) :
    F (edgeAt L j M) = edgeAt H (f j) M := by
  obtain ⟨P,Q,he,_⟩ := schmidt_decomposition M
  rw [he,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [← cross,map_mul,map_mul,map_mul]
  simp only [edgeAt,StarAlgHom.comp_apply,factor_eq,lay_left,lay_right,hf,hj]

structure Joined (e : (J ⊕ K) ≃ I) (H : Line I X Y Z) (L : Line J X Y Z) (R : Line K X Y Z)
    (j : J) : Prop where
  lsite : ∀ i,H.site (e (.inl i)) = L.site i
  rsite : ∀ i,H.site (e (.inr i)) = R.site i
  cleared : L.edge j = 0
  ledge : ∀ i,i ≠ j → H.edge (e (.inl i)) = L.edge i
  redge : ∀ i,H.edge (e (.inr i)) = R.edge i
  lnext : ∀ i,L.edge i ≠ 0 → H.p (e (.inl i)) = e (.inl (L.p i))
  rnext : ∀ i,R.edge i ≠ 0 → H.p (e (.inr i)) = e (.inr (R.p i))

variable {j : J}

namespace Joined
variable (h : Joined e H L R j)
include h
theorem left :
    ∑ i,edgeAt H (e (.inl i)) (H.edge (e (.inl i))) =
      west e _ (bonds X L.p L.edge)+edgeAt H (e (.inl j)) (H.edge (e (.inl j))) := by
  have hh (i : J) : edgeAt H (e (.inl i)) (H.edge (e (.inl i))) =
      west e _ (edgeAt L i (L.edge i))+
      if i = j then edgeAt H (e (.inl j)) (H.edge (e (.inl j))) else 0 := by
    by_cases he : i = j
    · subst i;simp [h.cleared]
    rw [if_neg he,add_zero,h.ledge i he]
    by_cases hz : L.edge i = 0
    · rw [hz,map_zero,map_zero,map_zero]
    exact (transport H L (fun i => e (.inl i)) (west e _) (west_one e) i (h.lnext i hz) _).symm
  rw [sum_congr rfl (fun i _ => hh i),bonds_sum,map_sum,sum_add_distrib,sum_ite_eq',if_pos (mem_univ j)]

theorem right :
    ∑ i,edgeAt H (e (.inr i)) (H.edge (e (.inr i))) = east e _ (bonds X R.p R.edge) := by
  rw [bonds_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [h.redge]
  by_cases hz : R.edge i = 0
  · rw [hz,map_zero,map_zero,map_zero]
  exact (transport H R (fun i => e (.inr i)) (east e _) (east_one e) i (h.rnext i hz) _).symm

theorem bonds_eq :
    bonds X H.p H.edge = west e _ (bonds X L.p L.edge)+east e _ (bonds X R.p R.edge)+
      edgeAt H (e (.inl j)) (H.edge (e (.inl j))) := by
  rw [bonds_sum,← Equiv.sum_comp e (fun i => edgeAt H i (H.edge i)),Fintype.sum_sum_type,h.left,h.right]
  abel
end Joined


end JointAreaLaws.Merge
