import Gibbs.Twins.Normalize

/-! # Return the reverse residual to the original amplitude space -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Twins
open CkgGap Ordered Alignment Double Loewner Shift
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

def observe (L : Energy μ) (R : Energy κ) :
    Matrix μ κ ℂ →ₗ[ℂ] Matrix μ κ ℂ where
  toFun := Levels.read L R
  map_add' Y Z := by rw [Levels.read,Matrix.mul_add,Matrix.add_mul]; rfl
  map_smul' a Y := by rw [Levels.read,Matrix.mul_smul,Matrix.smul_mul]; rfl

def reverse (L : Energy μ) (R : Energy κ) (Y : Matrix μ κ ℂ) :
    Matrix κ μ ℂ →ₗ[ℂ] Matrix μ κ ℂ where
  toFun Z := invroot L * L.Uᴴ * Y * Z * (Y * R.U * invroot R)
  map_add' Z W := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' a Z := by rw [Matrix.mul_smul,Matrix.smul_mul];rfl

lemma contraction (e : L.mat = Y*Yᴴ) (f : R.mat = Yᴴ*Y) (Z : Matrix κ μ ℂ) :
    matHsNorm (reverse L R Y Z) ≤ matHsNorm Z := by
  apply (matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
  apply (mul_le_of_le_one_right (matHsNorm_nonneg _) (other f)).trans
  exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ Z).trans
    (mul_le_of_le_one_left (matHsNorm_nonneg _) (normal e))

lemma through (L : Energy μ) (R : Energy κ) (Y : Matrix μ κ ℂ) (Z : Matrix κ μ ℂ)
    (i : μ) (j : κ) :
    reverse L R Y Z i j = (√(L.E i):ℂ)⁻¹ *
      Levels.read L R (Y*Z*Y) i j * (√(R.E j):ℂ)⁻¹ := by
  have e : reverse L R Y Z = invroot L * Levels.read L R (Y*Z*Y) * invroot R := by
    change invroot L * L.Uᴴ * Y * Z * (Y * R.U * invroot R) = _
    simp only [Levels.read,Matrix.mul_assoc]
  rw [e,invroot,invroot,mul_diagonal,diagonal_mul]

end Gibbs.Twins
