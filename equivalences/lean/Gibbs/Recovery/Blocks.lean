import Gibbs.Recovery.Pairing

/-! # A block contraction acting on stacked Hilbert--Schmidt operators -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs

variable {μ α κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype α]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
namespace Recovery
variable {e : Op ι →⋆ₐ[ℂ] Op μ} {X : Col μ α} {U : Op μ}

section
local instance : CStarAlgebra (Op μ) where

lemma contract_psd (u : ‖U‖ ≤ 1) : (1-Uᴴ * U).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self U
  rw [← Matrix.nonneg_iff_posSemidef,sub_nonneg]
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ h.nonneg).mp
  rw [l2_opNorm_conjTranspose_mul_self]
  exact mul_le_one₀ u (norm_nonneg _) u

end

lemma contract_trace (u : ‖U‖ ≤ 1) (X : Matrix μ α ℂ) :
    (trace ((U * X)ᴴ * (U * X))).re ≤ (trace (Xᴴ * X)).re := by
  have k := ((contract_psd u).conjTranspose_mul_mul_same X).trace_nonneg
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, trace_sub] at k
  rw [conjTranspose_mul,← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ Uᴴ U]
  exact (Complex.le_def.mp (sub_nonneg.mp k)).1

def blocks (V : Op (κ × α)) (Z : Col κ α) : Col κ α :=
  fun j => ∑ i, blockMap j i V * Z i

omit [DecidableEq κ] in
lemma blocks_col (V : Op (κ × α)) (Z : Col κ α) :
    column (blocks V Z) = V * column Z := by
  ext ⟨a,j⟩ b : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ i, blockMap j i V * Z i) a b = _
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun _ _ => by rw [Matrix.mul_apply]; rfl

variable [DecidableEq α]

lemma blocks_bound {V : Op (κ × α)} (p : ‖V‖ ≤ 1) (Z : Col κ α) :
    (trace (∑ j, (blocks V Z j)ᴴ * blocks V Z j)).re ≤
      (trace (∑ i, (Z i)ᴴ * Z i)).re := by
  rw [← column_product, ← column_product, blocks_col]
  exact contract_trace p _

omit [DecidableEq α] [DecidableEq κ] in
lemma block_star (V : Op (κ × α)) (i j : α) :
    (blockMap i j V)ᴴ = blockMap j i Vᴴ := rfl

lemma pushed (V : Op (κ × α)) (R : Op κ) (i j : α) :
    blockMap i j (leftOp κ α R * V * (leftOp κ α R)ᴴ) =
      R * blockMap i j V * Rᴴ := by
  rw [← embed_star]
  exact (block_right i j _ _).trans (congrArg (fun W => W * Rᴴ) (block_left i j V R))

end Recovery
end Gibbs
