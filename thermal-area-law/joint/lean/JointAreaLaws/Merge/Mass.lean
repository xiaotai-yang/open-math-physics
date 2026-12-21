import JointAreaLaws.Merge.Bonds

/-! Controlling the initial weight at a merge by the two calibrated children. The comparison is made separately for every pattern of removals. -/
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
open Conditioning
variable {j : J} {P : I → Field.Pair Y Z} {U : J → Field.Pair Y Z} {V : K → Field.Pair Y Z}
    {w : ℝ}

namespace Joined
variable (h : Joined e H L R j)
    (hl : ∀ i,P (e (.inl i)) = U i) (hr : ∀ i,P (e (.inr i)) = V i)
include h hl hr

theorem matrix_eq (F : Finset I) : H.matrix true P F =
    west e _ (L.matrix true U (flags e F).1) + east e _ (R.matrix true V (flags e F).2)
      + edgeAt H (e (.inl j)) (H.edge (e (.inl j))) := by
  have ha (i : J) : H.keep true P F (e (.inl i)) = L.keep true U (flags e F).1 i := by
    simp only [Line.keep,hl,h.lsite,flag_left]
  have hb (i : K) : H.keep true P F (e (.inr i)) = R.keep true V (flags e F).2 i := by
    simp only [Line.keep,hr,h.rsite,flag_right]
  rw [Line.matrix,Line.matrix,Line.matrix,h.bonds_eq,
    ← Equiv.sum_comp e (fun i => oneFactor i (H.keep true P F i)),Fintype.sum_sum_type]
  simp only [map_add,map_sum,west_one,east_one,ha,hb]
  abel

variable [Nonempty X] [Nonempty Y] [Nonempty Z]

theorem bound (hp : Legal P) (hu : Legal U) (hv : Legal V) (hb : ‖H.edge (e (.inl j))‖ ≤ b)
    (F : Finset I) :
    ‖(H.energy true hp F).mat -
      (((L.energy true hu (flags e F).1).pair (R.energy true hv (flags e F).2)).relabel
        (split e (X × Y × Z))).mat‖ ≤ b := by
  rw [pair,Line.energy_mat,Line.energy_mat,Line.energy_mat,h.matrix_eq hl hr,add_sub_cancel_left]
  exact (embed_norm _ _).trans hb

theorem mass (hp : Legal P) (hu : Legal U) (hv : Legal V) (hb : ‖H.edge (e (.inl j))‖ ≤ b)
    (h₁ : Flags.mass (Conditioning.weight L w U) ≤ 2*Conditioning.weight L w U ∅)
    (h₂ : Flags.mass (Conditioning.weight R w V) ≤ 2*Conditioning.weight R w V ∅) :
    Flags.mass (Conditioning.weight H w P) ≤ exp (2*b+2)*Conditioning.weight H w P ∅ := by
  rw [Conditioning.weight_eq _ _ hu,Flags.weight_empty] at h₁
  rw [Conditioning.weight_eq _ _ hv,Flags.weight_empty] at h₂
  rw [Conditioning.weight_eq _ _ hp]
  exact Flags.join (flags e) (empty e) (card e) (split e (X × Y × Z))
    (h.bound hl hr hp hu hv hb) h₁ h₂

end Joined


end JointAreaLaws.Merge
