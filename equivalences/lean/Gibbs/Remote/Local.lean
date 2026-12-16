import Gibbs.Remote.Joint
import Gibbs.Contraction.Inclusion
import Gibbs.Conditioning.Exterior

/-! # Pullbacks of joint tests use only the interior and a complete shell -/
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

lemma physical_twice (E : Exterior H.sites S) (u : U ⊆ Q) (q : Q ⊆ H.sites)
    (A : Op (Bits U)) :
    ((physical H E q).onAlgebra (localOp u)).mean A =
      (physical H E (u.trans q)).mean A := by
  rw [State.onAlgebra_mean,physical_mean,physical_mean,localOp_trans]

lemma local_extend (E : Exterior H.sites S) (u : U ⊆ Q) (q : Q ⊆ H.sites) (i : I ⊆ U)
    (σ : State (Bits I)) (p : 0 ≤ δ) {A : Op (Bits U)}
    (h : ProductTest (physical H E (u.trans q)) (localOp i) σ δ A)
    (k : (localOp u A).IsHermitian) :
    ProductTest (physical H E q) (localOp (i.trans u)) σ δ (localOp u A) := by
  rw [← local_comp i u]
  apply ProductTest.restrict (localOp u) _ _ k p
  rw [ProductTest,physical_twice,physical_twice]
  exact h

lemma skip_middle (E : Exterior H.sites S) (i : I ⊆ M) (l : M ⊆ Q) (q : Q ⊆ H.sites)
    (P : Channel (localOp l) (view E.m q)) {A : ExternalOp E}
    (w : ∀ X, Commute A (view E.m (show M \ I ⊆ H.sites from
        (sdiff_subset.trans l).trans q) X)) :
    ∃ Y, localOp (union_subset (i.trans l) (sdiff_subset : Q \ M ⊆ Q)) Y = P.pull A := by
  apply Central.support
  have s : Q \ (I ∪ (Q \ M)) ⊆ M \ I := by
    intro x hx
    obtain ⟨u,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨not_not.mp fun v =>
      b (mem_union_right _ (mem_sdiff.mpr ⟨u,v⟩)),fun v => b (mem_union_left _ v)⟩
  intro x hx
  refine comm_central (sdiff_subset.trans l : M \ I ⊆ Q) ?_ x (s hx)
  intro X
  have h := P.pull_commutes (B := A) (A := localOp (sdiff_subset : M \ I ⊆ M) X)
  rw [localOp_trans] at h
  apply h
  simpa only [view,StarAlgHom.comp_apply,localOp_trans] using w X

lemma lift_view (i : I ⊆ M) (l : M ⊆ Q) (q : Q ⊆ Λ) :
    (view m q).comp ((localOp l).comp (localOp i)) =
      view m ((i.trans l).trans q) := by
  ext A : 1
  simp only [view,StarAlgHom.comp_apply,localOp_trans]

end Remote
end Gibbs
