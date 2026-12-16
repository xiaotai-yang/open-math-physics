import Gibbs.Crossing.Order

/-! # Deleting only the crossing terms isolates the entire interior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

lemma factor (i : I ⊆ H.sites) (E : Exterior H.sites I) :
    ∃ K : Energy (Bits (H.sites \ I) × Bath E.m),
      (E.energy (H.sever i)).mat = (((H.piece i).pair K).relabel (order i E.m)).mat := by
  obtain ⟨V,h,k⟩ := exterior_inside i E.off E.herm
  let f := leftOp (Bits (H.sites \ I)) (Bath E.m)
  let g := leftOp H.Space (Bath E.m)
  let b := (sdiff_subset : H.sites \ I ⊆ H.sites)
  let K := Energy.ofHermitian (f (H.piece b).mat+V)
    ((embed_hermitian _ (H.piece b).hermitian).add h)
  refine ⟨K,?_⟩
  rw [Energy.relabel_mat,Energy.pair_mat,submatrix_add,Pi.add_apply,Pi.add_apply]
  erw [inside i,outside i]
  rw [Exterior.energy_mat,Sample.sever_mat]
  change g (localOp i (total I H.D) + localOp b (total (H.sites \ I) H.D)) + E.V =
    g (localOp i (H.piece i).mat) + keep E.m b K.mat
  have w : K.mat = f (H.piece b).mat + V := Energy.ofHermitian_mat _ _
  rw [map_add,w,map_add,show keep E.m b (f (H.piece b).mat) =
    g (localOp b (H.piece b).mat) from keep_left b _,Sample.piece_mat,Sample.piece_mat,
    show keep E.m b V = E.V from k,add_assoc]

lemma isolated (i : I ⊆ H.sites) (E : Exterior H.sites I) (X : Op (Bits I)) :
    E.value (H.sever i) (localOp i X) = (H.piece i).gibbs.mean X := by
  obtain ⟨K,q⟩ := factor i E
  let L := ((H.piece i).pair K).relabel (order i E.m)
  change (E.energy (H.sever i)).gibbs.mean (leftOp H.Space (Bath E.m) (localOp i X)) = _
  rw [L.mean_eq_of_mat_eq q,← inside i]
  unfold L
  rw [Energy.relabel_gibbs,Energy.pair_gibbs,State.relabel_mean,State.prod_mean,
    State.mean_one,mul_one]

end Gibbs.Crossing
