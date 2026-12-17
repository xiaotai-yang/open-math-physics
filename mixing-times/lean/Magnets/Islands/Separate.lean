import Magnets.Islands.Flow
import Gibbs.Static.Cut

/-! # Evolution and Gibbs expectations on a disconnected component -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Islands
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

open Gibbs.CKG
variable [DecidableEq μ] [DecidableEq ι] {D : Energy μ} {K : Energy ι}
  {P A : Op μ} {B C : Op ι} {f : Op μ →⋆ₐ[ℂ] Op ι}

variable {d : ℕ} {Λ I U : Region d} {H : Energy (Bits Λ)}
  {G : Energy (Bits I)} {J : Energy (Bits U)}
  {i : I ⊆ Λ} {j : U ⊆ Λ}

variable {S : Sample d} {r : I ⊆ S.sites}
def Separate (S : Sample d) (r : I ⊆ S.sites) : Prop := S.energy.mat = (S.sever r).mat

lemma Separate.sum (h : Separate S r) :
    S.energy.mat = localOp r (S.piece r).mat +
      localOp (sdiff_subset : S.sites \ I ⊆ S.sites)
        (S.piece (sdiff_subset : S.sites \ I ⊆ S.sites)).mat := by
  rw [h,S.sever_mat,S.piece_mat,S.piece_mat]

lemma Separate.flow (h : Separate S r) (X : Op (Bits I)) (Y : Op (Bits (S.sites \ I))) (t : ℝ) :
    Gibbs.flow S.sampler t (localOp r X * localOp sdiff_subset Y) =
      localOp r (Gibbs.flow (dynamics (S.piece r)) t X) *
      localOp sdiff_subset (Gibbs.flow (dynamics (S.piece sdiff_subset)) t Y) := by
  let b := (sdiff_subset : S.sites \ I ⊆ S.sites)
  have a : Acts (localOp r) (S.piece r) S.energy :=
    ⟨_,h.sum,fun A => localOp_disjoint b r sdiff_disjoint _ A⟩
  have k : Acts (localOp b) (S.piece b) S.energy :=
    ⟨_,h.sum.trans (add_comm _ _),fun A => localOp_disjoint r b sdiff_disjoint.symm _ A⟩
  exact pair_flow a k _ _ _

lemma Separate.lift (h : Separate S r) (X : Op (Bits I)) (t : ℝ) :
    Gibbs.flow S.sampler t (localOp r X) =
      localOp r (Gibbs.flow (dynamics (S.piece r)) t X) := by
  have k := h.flow X 1 t
  simp only [dynamics,flow_unital _ (CKG.unital _ _),map_one,mul_one] at k
  exact k

lemma Separate.mean (h : Separate S r) (X : Op (Bits I)) :
    S.target.mean (localOp r X) = (S.piece r).gibbs.mean X := by
  rw [Sample.target,Energy.mean_eq_of_mat_eq _ h]
  have k := S.sever_prod r X 1
  simpa only [State.mean_one,map_one,mul_one] using k

end Magnets.Islands
