import Gibbs.Layer.Exterior

/-! # The physical Gibbs responses agree exactly after regrouping -/
noncomputable section
open Finset Matrix Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Layer
variable {d n r s k m : ℕ} {δ a b J : ℝ} {Λ X Y : Region d} {Q U V : Region n}
  {H : Sample d} {K : Sample n} {F : Family d} {x y : Site d} {z : Site n}
  {φ : Site d ↪ Site n} {i : Λ.map φ ⊆ Q}
  {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

lemma enlarged (h : Copy H K φ) (E : Exterior K.sites (hood K.sites U r)) :
    (E.energy K.energy).mat = (((shrink h E).energy H.energy).relabel
      (rotate (order h.incl) (Bath E.m))).mat := by
  let p := rotate (order h.incl) (Bath E.m)
  rw [Energy.relabel_mat,Exterior.energy_mat,Exterior.energy_mat,h.energy]
  change leftOp _ (Bath E.m) (put h.incl H.energy.mat) + E.V =
    renameOp p (leftOp _ _ H.energy.mat + renameOp p.symm E.V)
  rw [map_add,return_op,regroup]

lemma value (h : Copy H K φ) (E : Exterior K.sites (hood K.sites U r))
    (A : Op H.Space) :
    E.value K.energy (put h.incl A) = (shrink h E).value H.energy A := by
  change (E.energy K.energy).gibbs.mean (leftOp _ (Bath E.m) (put h.incl A)) = _
  rw [Energy.mean_eq_of_mat_eq _ (enlarged h E),Energy.relabel_gibbs,←regroup]
  exact State.relabel_mean _ _ _

lemma test (h : Copy H K φ) (u : U ⊆ K.sites) (A : Op (Bits U)) (r : ℕ)
    (C : Op (Bits (source H φ U)))
    (g : ∀ E : Exterior K.sites (hood K.sites U r), E.value K.energy (localOp u A) =
        E.value K.energy (put h.incl (localOp source_sub C))) :
    K.target.mean (localOp u A) = H.target.mean (localOp source_sub C) := by
  have b := g (Exterior.none _ _ 0)
  rw [Exterior.none_value,Exterior.none_value] at b
  exact b.trans (h.read _)


end Gibbs.Layer
