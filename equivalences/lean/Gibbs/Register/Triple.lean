import Gibbs.Register.Extend

/-! # Propagation on data, old auxiliaries and fresh auxiliaries -/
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
variable {D G B K : Layout d} {U : Op ((D.pair G).V Λ)} {i : I ⊆ Λ}

lemma Local.zero (D : Layout d) (i : I ⊆ Λ) : Local D i 0 := ⟨0,map_zero _⟩

lemma by_triples (D G B : Layout d) (W : Op (D.V Λ × G.V Λ × B.V Λ)) (r : ℕ)
    (h : ∀ ⦃I : Region d⦄ (i : I ⊆ Λ) (A : Op (D.V I)) (X : Op (G.V I)) (Y : Op (B.V I)),
      Local (D.pair (G.pair B)) (hood_sub : hood Λ I r ⊆ Λ)
        (back W (D.incl i A ⊗ₖ (G.incl i X ⊗ₖ B.incl i Y)))) :
    Travels (D.pair (G.pair B)) W r := by
  apply Travels.by_tests
  intro I i Z
  change Op (D.V I × G.V I × B.V I) at Z
  change Local (D.pair (G.pair B)) _ (back W
    (tensorOp (D.incl i) (tensorOp (G.incl i) (B.incl i)) Z))
  induction Z using tensor_induction with
  | zero =>
    erw [map_zero,back,Matrix.mul_zero,Matrix.zero_mul]
    exact Local.zero _ _
  | add A A' u v =>
    erw [map_add,back,Matrix.mul_add,Matrix.add_mul]
    exact u.add v
  | tensor A R =>
    rw [tensor_test]
    induction R using tensor_induction with
    | zero =>
      erw [map_zero,kronecker_zero,back,Matrix.mul_zero,Matrix.zero_mul]
      exact Local.zero _ _
    | add X Y u v =>
      erw [map_add,kronecker_add,back,Matrix.mul_add,Matrix.add_mul]
      exact u.add v
    | tensor X Y => rw [tensor_test]; exact h _ A X Y

lemma Travels.keep_left (a : Travels (D.pair G) U r) (B : Layout d) :
    Travels (D.pair (G.pair B)) (mount (D.V Λ) (leftOp (G.V Λ) (B.V Λ)) U) r := by
  apply by_triples
  intro I i A X Y
  rw [← left_right (G.incl i X)]
  exact a.extension (Preserves.left G B) (Preserves.right B G) (lr _ _)
    (Local.at _ _ _) (Local.at _ _ _) (Local.at _ _ _)

lemma Travels.keep_right (a : Travels (D.pair G) U r) (B : Layout d) :
    Travels (D.pair (B.pair G)) (mount (D.V Λ) (rightOp (B.V Λ) (G.V Λ)) U) r := by
  apply by_triples
  intro I i A X Y
  rw [← left_right (B.incl i X),(lr _ _ _ _).eq]
  exact a.extension (Preserves.right G B) (Preserves.left B G)
    (fun A B => (lr _ _ B A).symm) (Local.at _ _ _) (Local.at _ _ _) (Local.at _ _ _)

end Register
end Gibbs
