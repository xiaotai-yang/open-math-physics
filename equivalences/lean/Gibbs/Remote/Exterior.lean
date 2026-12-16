import Gibbs.Remote.Local

/-!
# Independence of all exterior registers, including an arbitrarily large bath

The joint tests below need not factor into functions of the two ends.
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
variable {M : Region d} {l : ℕ}

def FarTest (H : Sample d) (E : Exterior H.sites S)
    (_i : I ⊆ H.sites) (M : Region d) (A : ExternalOp E) : Prop :=
  ∀ u : M \ I ⊆ H.sites, ∀ X, Commute A (view E.m u X)

def DistantProduct (H : Sample d) (E : Exterior H.sites S)
    (i : I ⊆ H.sites) (M : Region d) (δ : ℝ) : Prop :=
  ∀ A : ExternalOp E, A.IsHermitian → FarTest H E i M A →
    ProductTest (E.energy H.energy).gibbs (view E.m i) (reduce i H.target) δ A

lemma DistantProduct.relax {E : Exterior H.sites S} {i : I ⊆ H.sites}
    (h : DistantProduct H E i M δ) (k : δ ≤ ε) : DistantProduct H E i M ε :=
  fun A a q => (h A a q).relax k

lemma from_local (i : I ⊆ M) (u : M ⊆ Q) (q : Q ⊆ H.sites) (p : 0 ≤ δ)
    (E : Exterior H.sites S)
    (P : Channel (localOp u) (view E.m q))
    (k : CkgGap.trNorm ((E.energy H.energy).gibbs.mat - (P.send (physical H E q)).mat) ≤ ε)
    (t : ∀ X : Op (Bits (I ∪ (Q \ M))), X.IsHermitian →
      ProductTest (physical H E ((union_subset (i.trans u) sdiff_subset).trans q))
        (localOp (subset_union_left : I ⊆ I ∪ (Q \ M))) (reduce ((i.trans u).trans q) H.target) δ X) :
    DistantProduct H E ((i.trans u).trans q) M (δ + 2*ε) := by
  intro A a w
  rw [← lift_view i u q]
  apply recovered P a p k
  obtain ⟨X,e⟩ := skip_middle E i u q P (w _)
  have y := P.pull_hermitian a
  rw [← e] at y
  rw [local_comp,← e]
  exact local_extend E _ q subset_union_left _ p (t X (hermitian_of _ y)) y

lemma through_shell (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ M)
    (u : M ⊆ Q) (q : Q ⊆ S) (z : S ⊆ H.sites) (x : M.Nonempty)
    (y : hood H.sites M l ⊆ Q) (a : Apart r I (Q \ M)) (g : 2*(s+R) ≤ r)
    (w : hood H.sites (I ∪ (Q \ M)) s ⊆ S)
    (k : InsensitiveAt H (I ∪ (Q \ M)) ((union_subset (i.trans u) sdiff_subset).trans
      (q.trans z)) s δ) (p : 0 ≤ δ) (E : Exterior H.sites S) :
    DistantProduct H E (((i.trans u).trans q).trans z) M
      (5*δ + 2*recoveryError d R J (cutMass H.sites M H.D) l) := by
  obtain ⟨P,j⟩ := b.bath_recovery v u (q.trans z) x y (E.shrink q z)
  refine from_local i u (q.trans z) (by positivity) E P j (fun A t => ?_)
  exact local_product (b.range H v) a g _ subset_union_left w z k p E t

end Remote
end Gibbs
