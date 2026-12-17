import Magnets.Tiny.Gram

/-! # The cubic singlet splitting -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

open scoped ComplexOrder MatrixOrder Kronecker
namespace Chiral.Tiny
variable {α β γ ι κ : Type}

open Purity Double


theorem quadratic :
    blockP * (first * first) * blockP = blockP * ((3:ℂ) • (1:Op Eight)) * blockP := by
  apply to_projection
  have h := congrArg mat normed
  simp only [mat_times,mat_wedge,testV,Matrix.smul_mul,Matrix.mul_smul,conjTranspose_smul,
    conjTranspose_mul,first_herm.eq,Complex.star_def,map_ofNat,Int.cast_ofNat,Matrix.mul_assoc] at h
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  linear_combination (norm := module) (1/256:ℂ) • h

theorem splitting :
    blockP * ((1/4:ℂ) • (first*first*first) -
      (1/2:ℂ) • (second*first+first*second)) * blockP =
      blockP * cubic * blockP := by
  apply to_projection
  have h := congrArg mat cubic_form
  simp only [mat_sub,mat_times,mat_plus,mat_wedge,testV,testVV,testW,testC,
    Matrix.smul_mul,Matrix.mul_smul,conjTranspose_smul,conjTranspose_mul,first_herm.eq,
    second_herm.eq,Complex.star_def,map_ofNat,Int.cast_ofNat,Int.cast_neg,Matrix.mul_assoc] at h
  simp only [cubic,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.mul_assoc]
  linear_combination (norm := module) (1/16384:ℂ) • h

end Chiral.Tiny
end Magnets
