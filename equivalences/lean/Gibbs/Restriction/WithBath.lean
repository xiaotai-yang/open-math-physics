import Gibbs.Restriction.Separate

/-! # The same identity holds with the entire exterior coupling -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Restriction
open Contraction Recovery

variable {d m r R : ℕ} {Λ Q I : Region d} {H T : Sample d} {F G : Family d} {J δ : ℝ}


variable {h : T.sites ⊆ H.sites}

lemma extended_mat (l : Isolated (H:=H) (T:=T) h) (E : Exterior T.sites (hood T.sites I r)) :
    ((extend h E).energy H.energy).mat =
    (((E.energy T.energy).pair (rest H T)).relabel (order h E.m)).mat := by
  rw [Energy.relabel_mat,Energy.pair_mat,submatrix_add,Pi.add_apply,Pi.add_apply]
  erw [first h,second h]
  let f := leftOp H.Space (Bath E.m)
  let g := leftOp T.Space (Bath E.m)
  rw [Exterior.energy_mat,Exterior.energy_mat]
  change f H.energy.mat + keep E.m h E.V = keep E.m h (g T.energy.mat+E.V) +
    f (localOp sdiff_subset (rest H T).mat)
  rw [l,map_add,map_add,show keep E.m h (g T.energy.mat) = f (localOp h T.energy.mat)
    from keep_left h _]
  exact add_right_comm _ _ _

lemma value (l : Isolated (H:=H) (T:=T) h)
    (E : Exterior T.sites (hood T.sites I r)) (X : Op T.Space) :
    (extend h E).value H.energy (localOp h X) = E.value T.energy X := by
  let G := ((E.energy T.energy).pair (rest H T)).relabel (order h E.m)
  let Y := leftOp T.Space (Bath E.m) X
  change ((extend h E).energy H.energy).gibbs.mean
    (leftOp H.Space (Bath E.m) (localOp h X)) = (E.energy T.energy).gibbs.mean Y
  erw [G.mean_eq_of_mat_eq (extended_mat l E),←keep_left,←first]
  unfold G
  rw [Energy.relabel_gibbs,Energy.pair_gibbs,State.relabel_mean,State.prod_mean,
    State.mean_one,mul_one]

end Gibbs.Restriction
