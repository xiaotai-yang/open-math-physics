import Gibbs.Double.Bridges

/-! # Doubled boundary insensitivity from the physical marginal on a window -/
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

def insensitive (H : Sample d) (i : I ⊆ H.sites) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ E : Exterior H.sites (hood H.sites I s),
    Within (doubled (E.energy H.energy).gibbs (view E.m i))
      (doubled H.target (localOp i)) δ

lemma view_trans (i : I ⊆ Q) (q : Q ⊆ Λ) :
    (view m q).comp (localOp i) = view m (i.trans q) := by
  ext A : 1
  simp only [view,StarAlgHom.comp_apply,localOp_trans]

lemma external_window (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ Q) (q : Q ⊆ H.sites)
    (x : I.Nonempty) (w : hood H.sites I r ⊆ Q)
    (y : hood H.sites Q s ⊆ S) (z : S ⊆ H.sites)
    (k : InsensitiveAt H Q q s δ) (E : Exterior H.sites S) :
    Within (doubled (E.energy H.energy).gibbs (view E.m (i.trans q)))
      (doubled H.target (localOp (i.trans q))) (2 * cost H I R J r + 2*sqrt δ) := by
  have a := b.bath_window v i q x w (E.shrink (Subset.trans (sub_hood q) y) z)
  have c : Within (physical H E q) (H.target.onAlgebra (localOp q)) δ := by
    rw [Within,← State.tests_iff]
    intro A
    rw [physical_mean,State.onAlgebra_mean]
    exact k (E.shrink y z) A
  have l : windowGap (E.energy H.energy).gibbs (localOp i) (view E.m q) ≤
      cost H I R J r := a
  have h := compare l (plain_window b v i q x w) c
  rw [view_trans,local_comp] at h
  exact h.relax (by linarith)

lemma local_copy (b : Bounds F R J) (v : H ∈ F) (i : I ⊆ H.sites) (x : I.Nonempty)
    (w : 2*s ≤ r)
    (k : InsensitiveAt H (hood H.sites I s) hood_sub s δ) :
    insensitive H i r (2 * cost H I R J s + 2*sqrt δ) := by
  intro E
  exact external_window b v (sub_hood i) hood_sub x (Subset.refl _) (double_hood (by omega))
    hood_sub k E

end Double
end Gibbs
