import Gibbs.Restriction.Exterior

/-! # Move the bath alongside the open subsystem -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Restriction
open Contraction Recovery

variable {d m r R : ℕ} {Λ Q I : Region d} {H T : Sample d} {F G : Family d} {J δ : ℝ}


def order (h : Q ⊆ Λ) (m : ℕ) : Bits Λ × Bath m ≃ (Bits Q × Bath m) × Bits (Λ\Q) where
  toFun x := (((split h x.1).1,x.2),(split h x.1).2)
  invFun y := ((split h).symm (y.1.1,y.2),y.1.2)
  left_inv x := by
    change ((split h).symm (split h x.1),x.2) = x
    rw [Equiv.symm_apply_apply]
  right_inv y := by simp

lemma first (h : Q ⊆ Λ) (Y : Op (Bits Q × Bath m)) :
    (Y ⊗ₖ (1 : Op (Bits (Λ\Q)))).submatrix (order h m) (order h m) = keep m h Y := by
  ext x y : 1
  change _ = localOp h (blockMap x.2 y.2 Y) x.1 y.1
  rw [localOp,onFactor_apply]
  rfl

lemma second (h : Q ⊆ Λ) (m : ℕ) (Y : Op (Bits (Λ\Q))) :
    ((1 : Op (Bits Q × Bath m)) ⊗ₖ Y).submatrix (order h m) (order h m) =
      leftOp (Bits Λ) (Bath m) (localOp sdiff_subset Y) := by
  rw [localOp_complement h]
  change _ = _ ⊗ₖ (1 : Op (Bath m))
  ext x y : 1
  simp only [order,Equiv.coe_fn_mk,submatrix_apply,kroneckerMap_apply,one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all

end Gibbs.Restriction
