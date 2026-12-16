import Gibbs.Static.Away

/-!
# Delete a cut exactly

An arbitrary region and its complement need not be cubes. No mixing assumption
will be used on either side separately.
-/
noncomputable section
open Finset Matrix
open scoped Kronecker Matrix.Norms.L2Operator
namespace Gibbs

variable {d : ℕ} {Λ Q X Y : Region d}

def crossing (Λ Q : Region d) :=
  supports Λ \ (supports Q ∪ supports (Λ \ Q))

lemma supports_disjoint (Λ Q : Region d) :
    Disjoint (supports Q) (supports (Λ \ Q)) := by
  rw [Finset.disjoint_left]
  intro T hu hv
  obtain ⟨⟨x,hx⟩,u⟩ := mem_supports.mp hu
  exact (mem_sdiff.mp ((mem_supports.mp hv).2 hx)).2 (u hx)

lemma crossing_decomp (h : Q ⊆ Λ) (D : Interaction d) :
    total Λ D = (∑ T ∈ crossing Λ Q, term Λ D T) +
      (localOp h (total Q D) + localOp (sdiff_subset : Λ \ Q ⊆ Λ) (total (Λ \ Q) D)) := by
  rw [total_restrict, total_restrict, ← sum_union (supports_disjoint Λ Q)]
  exact (sum_sdiff (union_subset (supports_mono h) (supports_mono sdiff_subset))).symm

namespace Sample
variable (S : Sample d)

def piece (h : Q ⊆ S.sites) : Energy (Bits Q) :=
  Energy.ofHermitian (total Q S.D) (S.herm.restrict h).total

lemma piece_mat (h : Q ⊆ S.sites) : (S.piece h).mat = total Q S.D :=
  Energy.ofHermitian_mat _ _

def sever (h : Q ⊆ S.sites) : Energy S.Space :=
  ((S.piece h).pair (S.piece (sdiff_subset : S.sites \ Q ⊆ S.sites))).relabel (split h)

lemma sever_mat (h : Q ⊆ S.sites) :
    (S.sever h).mat = localOp h (total Q S.D) +
      localOp (sdiff_subset : S.sites \ Q ⊆ S.sites) (total (S.sites \ Q) S.D) := by
  rw [sever, Energy.relabel_mat, Energy.pair_mat, piece_mat, piece_mat,
    localOp_complement h, localOp, onFactor_apply]
  rfl

lemma sever_change (h : Q ⊆ S.sites) :
    (S.sever h).mat - S.energy.mat = -(∑ T ∈ crossing S.sites Q, term S.sites S.D T) := by
  rw [sever_mat, energy_mat, crossing_decomp h]
  abel

lemma sever_prod (h : Q ⊆ S.sites) (A : Op (Bits Q)) (B : Op (Bits (S.sites \ Q))) :
    (S.sever h).gibbs.mean
      (localOp h A * localOp (sdiff_subset : S.sites \ Q ⊆ S.sites) B) =
    (S.piece h).gibbs.mean A * (S.piece sdiff_subset).gibbs.mean B := by
  rw [sever, Energy.relabel_gibbs, Energy.pair_gibbs, localOp_complement h, localOp,
    onFactor_apply, submatrix_mul_equiv, ← mul_kronecker_mul, mul_one, one_mul,
    State.relabel_mean, State.prod_mean]

lemma sever_independent (h : Q ⊆ S.sites) (A : Op (Bits Q)) (B : Op (Bits (S.sites \ Q))) :
    covariance (S.sever h).gibbs (localOp h A) (localOp sdiff_subset B) = 0 := by
  have a := S.sever_prod h A 1
  have b := S.sever_prod h 1 B
  rw [map_one, mul_one, State.mean_one, mul_one] at a
  rw [map_one, one_mul, State.mean_one, one_mul] at b
  rw [covariance, S.sever_prod h, a, b, sub_self]

theorem sever_covariance (h : Q ⊆ S.sites) (x : X ⊆ Q) (y : Y ⊆ S.sites \ Q)
    (A : Op (Bits X)) (B : Op (Bits Y)) :
    covariance (S.sever h).gibbs (localOp (x.trans h) A)
      (localOp (y.trans sdiff_subset) B) = 0 := by
  have k := S.sever_independent h (localOp x A) (localOp y B)
  rw [localOp_trans, localOp_trans] at k
  exact k

end Sample
end Gibbs
