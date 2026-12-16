import Gibbs.Restriction.Reorder
import Gibbs.Static.Cut

/-! # Restriction of the Gibbs state of a disconnected volume -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Restriction
open Contraction Recovery

variable {d m r R : ℕ} {Λ Q I : Region d} {H T : Sample d} {F G : Family d} {J δ : ℝ}


def Isolated (h : T.sites ⊆ H.sites) :=
  H.energy.mat = localOp h T.energy.mat +
    localOp (sdiff_subset : H.sites \ T.sites ⊆ H.sites)
      (H.piece (sdiff_subset : H.sites \ T.sites ⊆ H.sites)).mat

def rest (H T : Sample d) :=
  H.piece (sdiff_subset : H.sites \ T.sites ⊆ H.sites)

variable {h : T.sites ⊆ H.sites}

lemma ground (l : Isolated (H:=H) (T:=T) h) (X : Op T.Space) :
    H.target.mean (localOp h X) = T.target.mean X := by
  let G := (T.energy.pair (rest H T)).relabel (split h)
  have k : H.energy.mat = G.mat := by
    unfold G
    rw [Energy.relabel_mat,Energy.pair_mat,submatrix_add]
    rw [l,localOp_complement h]
    rfl
  rw [Sample.target,G.mean_eq_of_mat_eq k]
  unfold G
  rw [Energy.relabel_gibbs,Energy.pair_gibbs,localOp,onFactor_apply,State.relabel_mean,
    State.prod_mean,State.mean_one,mul_one]
  rfl

end Gibbs.Restriction
