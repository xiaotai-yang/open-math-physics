import Gibbs.Envelope.Order

/-! # Two elementary inequalities on rectangular amplitudes -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Envelope
open CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {X Z S T G U V A B K : Op μ} {Y : Matrix μ κ ℂ} {a b c r s t α ε : ℝ}
  {Φ : Op μ →L[ℂ] Op μ}
  [Fintype ι] {C : ι → Op μ} {D : ι → Op κ} {w : ι → ℝ} {i : ι}

local instance : CStarAlgebra (Op κ) where

lemma product (B : Op κ) : B * Bᴴ ≤ ((‖B‖^2:ℝ):ℂ) • (1:Op κ) := by
  have y := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg ‖B‖)
    (posSemidef_self_mul_conjTranspose B).nonneg).mp
    ((norm_mul_le B Bᴴ).trans_eq (by rw [l2_opNorm_conjTranspose,sq]))
  rw [Algebra.algebraMap_eq_smul_one] at y
  rw [Complex.coe_smul]
  exact y

omit [DecidableEq μ] in
lemma right (Y : Matrix μ κ ℂ) (B : Op κ) :
    (Y*B)*(Y*B)ᴴ ≤ ((‖B‖^2:ℝ):ℂ) • (Y*Yᴴ) := by
  have s := (Matrix.le_iff.mp (product B)).mul_mul_conjTranspose_same Y
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    ← Matrix.mul_assoc Y B,Matrix.mul_assoc (Y*B),←conjTranspose_mul] at s
  exact Matrix.le_iff.mpr s

omit [DecidableEq μ] [DecidableEq κ] in
lemma two (Y Z : Matrix μ κ ℂ) :
    (Y+Z)*(Y+Z)ᴴ ≤ (2:ℂ) • (Y*Yᴴ+Z*Zᴴ) := by
  rw [←sub_nonneg,two_smul]
  have e := (posSemidef_self_mul_conjTranspose (Y-Z)).nonneg
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub] at e
  rw [conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  exact e.trans_eq (by abel)

end Gibbs.Envelope
