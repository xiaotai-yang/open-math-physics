import Gibbs.Register.Layout
import Gibbs.Register.Rotate

/-! # Supports on a lattice of joint data and auxiliary registers -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
open Remote CkgGap
open Double
open Alignment
open Purity CompactChange
open Patch
namespace Register
variable {d : ℕ} {Λ I S Q T X Y : Region d} {n r s : ℕ}

variable {D G : Layout d} {A B U : Op (D.V Λ)} {i : I ⊆ Λ} {t : T ⊆ Λ}

def Local (D : Layout d) {I Λ : Region d} (i : I ⊆ Λ) (A : Op (D.V Λ)) :=
  ∃ X, D.incl i X = A

lemma Local.at (D : Layout d) (i : I ⊆ Λ) (X : Op (D.V I)) :
    Local D i (D.incl i X) := ⟨_,rfl⟩

lemma Local.up (h : Local D i A) (m : I ⊆ T) (t : T ⊆ Λ) : Local D t A := by
  obtain ⟨X,rfl⟩ := h
  exact ⟨D.incl m X,D.nest m t X⟩

lemma Local.commutes (h : Local D i A) (k : Local D t B) (v : Disjoint I T) :
    Commute A B := by
  obtain ⟨X,rfl⟩ := h
  obtain ⟨Y,rfl⟩ := k
  exact D.apart i t v X Y

lemma Local.adjoint (h : Local D i A) : Local D i Aᴴ := by
  obtain ⟨X,rfl⟩ := h
  exact ⟨Xᴴ,embed_star _ _⟩

lemma Local.mul (h : Local D i A) (k : Local D i B) : Local D i (A*B) := by
  obtain ⟨X,rfl⟩ := h
  obtain ⟨Y,rfl⟩ := k
  exact ⟨X*Y,map_mul _ _ _⟩

lemma Local.add (h : Local D i A) (k : Local D i B) : Local D i (A+B) := by
  obtain ⟨X,rfl⟩ := h
  obtain ⟨Y,rfl⟩ := k
  exact ⟨X+Y,map_add _ _ _⟩

lemma Local.back (u : Local D i U) (h : Local D i A) :
    Local D i (back U A) := (u.adjoint.mul h).mul u

lemma Local.both {B : Op (G.V Λ)} (a : Local D i A) (b : Local G i B) :
    Local (D.pair G) i (A ⊗ₖ B) := by
  obtain ⟨X,rfl⟩ := a
  obtain ⟨Y,rfl⟩ := b
  exact ⟨X ⊗ₖ Y,D.pair_test G _ _ _⟩

lemma Local.left (G : Layout d) (a : Local D i A) :
    Local (D.pair G) i (leftOp _ _ A) :=
  a.both (G := G) ⟨1,map_one _⟩

lemma Local.right (G : Layout d) (a : Local D i A) :
    Local (G.pair D) i (rightOp _ _ A) := by
  rw [right_test]
  exact Local.both (D := G) ⟨1,map_one _⟩ a

end Register
end Gibbs
