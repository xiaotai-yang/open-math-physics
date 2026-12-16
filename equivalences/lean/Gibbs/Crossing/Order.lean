import Gibbs.Separation.Shell
import Gibbs.Static.Cut

/-! # Grouping a protected region against the complete exterior and bath -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Crossing
open Contraction Recovery Separation
variable {d R r s m n α ℓ : ℕ} {H : Sample d} {F : Family d}
  {Λ I S U Q T : Region d} {i : I ⊆ Λ} {x y : Site d}
  {J a c C b u v ε δ W t : ℝ}

def order (h : I ⊆ Λ) (m : ℕ) : Bits Λ × Bath m ≃ Bits I × (Bits (Λ\I) × Bath m) :=
  ((Gibbs.split h).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

lemma inside (h : I ⊆ Λ) (m : ℕ) (A : Op (Bits I)) :
    (A ⊗ₖ (1 : Op (Bits (Λ\I) × Bath m))).submatrix (order h m) (order h m) =
      leftOp (Bits Λ) (Bath m) (localOp h A) := by
  change _ = (localOp h A) ⊗ₖ (1 : Op (Bath m))
  ext x y : 1
  simp only [order,Equiv.trans_apply,Equiv.prodCongr_apply,
    Equiv.prodAssoc_apply,submatrix_apply,kroneckerMap_apply,localOp,onFactor_apply,
    one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

lemma outside (h : I ⊆ Λ) (Y : Op (Bits (Λ\I) × Bath m)) :
    ((1 : Op (Bits I)) ⊗ₖ Y).submatrix (order h m) (order h m) =
      keep m sdiff_subset Y := by
  ext x y : 1
  change _ = localOp sdiff_subset (blockMap x.2 y.2 Y) x.1 y.1
  rw [localOp_complement h]
  rfl

end Gibbs.Crossing
