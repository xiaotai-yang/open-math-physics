import Gibbs.Purity.Local

/-! # The large exterior can be purified using only its nearby collar -/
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

lemma large (i : I ⊆ H.sites) (t : T ⊆ H.sites) (u : Disjoint I T)
    (v : Within ((reference H).onAlgebra (separate i t u).joint)
      (((reference H).onAlgebra (sites i)).prod ((reference H).onAlgebra (sites t))) δ) :
    Certificate H t (sdiff_subset : H.sites \ I ⊆ H.sites) δ := by
  have a := reverse_pair _ (separate t i u.symm) v
  obtain ⟨A,e,b,m,k⟩ := test _ (pure_purification _) a
  let p := (Gibbs.split i).trans (Equiv.prodComm _ _)
  obtain ⟨X,n,rfl⟩ := placed_bound (separate sdiff_subset i sdiff_disjoint)
    (paired_split p) b e
  exact ⟨X,n,e,m,k⟩

lemma outside (i : I ⊆ H.sites) (v : product H i r δ) :
    Certificate H (sdiff_subset : H.sites \ hood H.sites I r ⊆ H.sites)
      (sdiff_subset : H.sites \ I ⊆ H.sites) δ := by
  apply large i _ (exterior_disjoint i r)
  exact pair_distance (RealForm.localOp i) (RealForm.localOp _) _ v

end Purity
open Purity
variable {d r s a k : ℕ} {I : Region d} {H : Sample d} {F : Family d} {δ : ℝ}

theorem DoubleAt.purity (z : DoubleAt F a k s δ) (v : H ∈ F) (i : I ⊆ H.sites)
    (x : I.Nonempty) (y : Small I (a*s)) (u : 6*s ≤ r) (w : r ≤ k*s) :
    Certificate H i (hood_sub : hood H.sites I r ⊆ H.sites) δ ∧
    Certificate H (sdiff_subset : H.sites \ hood H.sites I r ⊆ H.sites)
      (sdiff_subset : H.sites \ I ⊆ H.sites) δ := by
  have m := (z H v I i x y r u w).2
  exact ⟨forward i m,outside i m⟩

end Gibbs
