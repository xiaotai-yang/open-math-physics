import Gibbs.Purity.Flip
import Gibbs.Double.Amplification

/-! # Purity tests on a lattice with an arbitrary exterior -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
namespace Purity
variable {d R r s a k : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}

abbrev sites (i : I ⊆ Λ) := both (localOp i)

abbrev reference (H : Sample d) := purification H.target

lemma separate (i : I ⊆ Λ) (t : T ⊆ Λ) (u : Disjoint I T) :
    Together (sites i) (sites t) := Both.commutes (separated i t u)

def Certificate (H : Sample d) (i : I ⊆ H.sites) (t : T ⊆ H.sites) (δ : ℝ) :=
  ∃ X, ‖X‖ ≤ 1 ∧ Contraction.Effect (sites t X) ∧
    ((reference H).mean (sites t X)).re ≤ δ ∧
    Decouples.{0} (sites i) ((reference H).onAlgebra (sites i)) (sites t X)

lemma certify (i : I ⊆ H.sites) (t : T ⊆ H.sites)
    (h : Together (sites i) (sites (sdiff_subset : H.sites \ T ⊆ H.sites)))
    (v : Within ((reference H).onAlgebra h.joint) (((reference H).onAlgebra (sites i)).prod
      ((reference H).onAlgebra (sites (sdiff_subset : H.sites \ T ⊆ H.sites)))) δ) :
    Certificate H i t δ := by
  obtain ⟨A,e,b,m,k⟩ := test h (pure_purification _) v
  obtain ⟨X,n,rfl⟩ := placed_bound (separate t sdiff_subset sdiff_disjoint.symm)
    (paired_split (Gibbs.split t)) b e
  exact ⟨X,n,e,m,k⟩

lemma forward (i : I ⊆ H.sites) (v : product H i r δ) :
    Certificate H i (hood_sub : hood H.sites I r ⊆ H.sites) δ := by
  apply certify i _ (separate i _ (exterior_disjoint i r))
  exact pair_distance (RealForm.localOp i) (RealForm.localOp _) _ v

end Purity
end Gibbs
