import Gibbs.Crossing.Decouple
import Gibbs.Entropy.DataProcessing

/-! # A relative entropy bound uniform in the size and strength of the bath -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

lemma sever_norm (H : Sample d) (i : I ⊆ H.sites) :
    ‖(H.sever i).mat - H.energy.mat‖ ≤ cutMass H.sites I H.D := by
  rw [Sample.sever_change,norm_neg]
  exact (norm_sum_le _ _).trans (sum_le_sum fun X _ => term_bound _ _ X)

lemma joint_cost (i : I ⊆ H.sites) (E : Exterior H.sites I) :
    (E.energy H.energy).gibbs.entropy (E.energy (H.sever i)).gibbs ≤
      2 * cutMass H.sites I H.D := by
  refine ((E.energy H.energy).entropy_change _ _).trans ?_
  rw [State.entropy_self,zero_add,Exterior.energy_mat,Exterior.energy_mat,
    add_sub_add_right_eq_sub]
  have a := embed_norm (leftOp H.Space (Bath E.m)) ((H.sever i).mat-H.energy.mat)
  rw [map_sub] at a
  exact mul_le_mul_of_nonneg_left (a.trans (sever_norm H i)) zero_le_two

theorem marginal_cost (i : I ⊆ H.sites) (E : Exterior H.sites I) :
    (E.reduced H.energy i).entropy (H.piece i).gibbs ≤ 2*cutMass H.sites I H.D := by
  have a (X : Op (Bits I)) : (E.reduced H.energy i).mean X =
      (E.energy H.energy).gibbs.mean (view E.m i X) := E.reduced_mean _ _ _
  have b (X : Op (Bits I)) : (H.piece i).gibbs.mean X =
      (E.energy (H.sever i)).gibbs.mean (view E.m i X) := (isolated i E X).symm
  have m := (E.energy H.energy).gibbs.covered_of_faithful _
    (E.energy (H.sever i)).faithful
  exact (restrict_entropy (view E.m i) m a b).2.trans (joint_cost i E)

end Gibbs.Crossing
