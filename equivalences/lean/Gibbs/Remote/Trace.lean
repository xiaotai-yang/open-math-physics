import Gibbs.Remote.JointAlgebra
import Gibbs.Remote.Theorem

/-!
# Trace norm against the actual exterior marginal

The right subsystem contains both the exterior qubits and the entire
bath. Even when the exterior is empty, this includes the full bath.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Remote
variable {d R r s : ℕ} {Λ I S Q T U A : Region d} {m n : ℕ} {J : ℝ}
variable {H : Sample d} {F : Family d} {δ ε : ℝ}
open Contraction
variable {M : Region d}

lemma together_far (m : ℕ) (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T) :
    Together (view m i) (keep m t) := fun _ _ => across i t h _ _

lemma joint_away (m : ℕ) (i : I ⊆ Λ) (t : T ⊆ Λ) (h : Disjoint I T)
    (u : U ⊆ Λ) (a : Disjoint U I) (b : Disjoint U T)
    (A : Op (Bits I × (Bits T × Bath m))) (X : Op (Bits U)) :
    Commute ((together_far m i t h).joint A) (view m u X) := by
  induction A using tensor_induction with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add A B k l => rw [map_add]; exact k.add_left l
  | tensor A B =>
    rw [Together.test]
    exact (((localOp_disjoint _ _ a X A).map (leftOp _ (Bath m))).symm).mul_left
      (across _ _ b X B).symm

lemma DistantProduct.trace {E : Exterior H.sites S} {i : I ⊆ H.sites}
    (p : DistantProduct H E i M δ) (k : 0 ≤ δ)
    (t : T ⊆ H.sites) (x : I ⊆ M) (y : Disjoint M T) :
    let ρ := (E.energy H.energy).gibbs
    let j := (together_far E.m i t (y.mono_left x)).joint
    CkgGap.trNorm ((ρ.onAlgebra j).mat -
      ((reduce i H.target).prod (ρ.onAlgebra (keep E.m t))).mat) ≤ δ := by
  intro ρ j
  apply Together.joint_distance (together_far E.m i t (y.mono_left x)) k
  intro A a
  exact p (j A) (embed_hermitian j a) (fun u X =>
    joint_away E.m i t (y.mono_left x) u sdiff_disjoint (y.mono_left sdiff_subset) A X)

end Remote
end Gibbs
