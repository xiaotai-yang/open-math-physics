import Gibbs.Double.Union
import Gibbs.Remote.Trace

/-! # Joint independence for the original Gibbs state -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
namespace Double
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
open Contraction
variable {M : Region d}

lemma commute_joint (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T)
    (u : U ⊆ Λ) (a : Disjoint U I) (b : Disjoint U T)
    (A : Op (Bits I × Bits T)) (X : Op (Bits U)) :
    Commute ((separated i t h).joint A) (localOp u X) := by
  induction A using tensor_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add A B k l => rw [map_add]; exact k.add_left l
  | tensor A B =>
    rw [Together.test]
    exact (localOp_disjoint _ _ a.symm _ X).mul_left (localOp_disjoint _ _ b.symm _ X)

lemma nochange {i : I ⊆ H.sites}
    (v : DistantProduct H (Exterior.none _ S 0) i M δ) (p : 0 ≤ δ)
    {A : Op H.Space} (k : A.IsHermitian)
    (c : ∀ u : M \ I ⊆ H.sites, ∀ X, Commute A (localOp u X)) :
    ProductTest H.target (localOp i) (reduce i H.target) δ A := by
  let g := leftOp H.Space (Bath 0)
  have a := v (g A) (embed_hermitian _ k) (fun u X => (c u X).map g)
  change ProductTest ((Exterior.none H.sites S 0).energy H.energy).gibbs (g.comp (localOp i))
    (reduce i H.target) δ (g A) at a
  rw [ProductTest] at a
  erw [reset_embed (localOp i) (reduce i H.target) A g] at a
  have b (X : Op H.Space) :
      ((Exterior.none H.sites S 0).energy H.energy).gibbs.mean (g X) = H.target.mean X :=
    Exterior.none_value _ _ _
  rw [b,b] at a
  exact a.trans (mul_le_mul_of_nonneg_left (embed_norm g A) p)

lemma actual {i : I ⊆ H.sites}
    (v : DistantProduct H (Exterior.none _ S 0) i M δ) (p : 0 ≤ δ)
    (t : T ⊆ H.sites) (x : I ⊆ M) (y : Disjoint M T) :
    Within (H.target.onAlgebra (separated i t (y.mono_left x)).joint)
      ((reduce i H.target).prod (H.target.onAlgebra (localOp t))) δ := by
  apply Together.joint_distance _ p
  intro A a
  exact nochange v p (embed_hermitian _ a) (fun u X =>
    commute_joint i t (y.mono_left x) u sdiff_disjoint (y.mono_left sdiff_subset) A X)

end Double
end Gibbs
