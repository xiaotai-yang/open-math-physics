import Gibbs.Rotation.Cayley

/-! # Exact control of the linear and quadratic terms of a rotation -/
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
open Register Grid
open Register.Vacuum
namespace Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]
variable {ρ σ ω : State μ} {P Q A B Y X U V : Op μ} {δ ε η : ℝ}

omit [Fintype μ] [DecidableEq μ] in
lemma half_sum (X : Op μ) : (2:ℂ) • ((1/2:ℂ) • X) = X := by
  rw [smul_smul,show (2:ℂ)*(1/2) = 1 by norm_num,one_smul]

lemma cayley (h : Bᴴ = -B) : ∃ U : Op μ, U ∈ unitary _ ∧
    ‖U-1‖ ≤ ‖B‖ ∧ ‖U-1-B‖ ≤ ‖B‖^2 := by
  have s : ((1/2:ℂ) • B)ᴴ = -((1/2:ℂ) • B) := by
    rw [conjTranspose_smul,h,smul_neg]
    simp
  obtain ⟨U,u,e⟩ := solve_skew s
  have k : (2:ℂ) • (U-1) = (U+1)*B := by
    rw [e,← Matrix.mul_smul,half_sum]
  have m : ‖U-1‖ ≤ ‖B‖ := by
    have p := norm_add_le (U*B) B
    have t := congrArg norm k
    rw [norm_smul,Complex.norm_ofNat,Matrix.add_mul,one_mul] at t
    rw [CStarRing.norm_mem_unitary_mul _ u] at p
    linarith
  refine ⟨U,u,m,?_⟩
  have j : (2:ℂ) • (U-1-B) = (U-1)*B := by
    rw [smul_sub,k,two_smul,Matrix.add_mul,Matrix.sub_mul,one_mul]
    abel
  have t := congrArg norm j
  rw [norm_smul,Complex.norm_ofNat] at t
  have q := (norm_mul_le (U-1) B).trans (mul_le_mul_of_nonneg_right m (norm_nonneg _))
  nlinarith [sq_nonneg ‖B‖]

end Rotation
end Gibbs
