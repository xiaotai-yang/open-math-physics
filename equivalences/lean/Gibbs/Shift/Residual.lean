import Gibbs.Shift.Estimate

/-! # A resolvent bound for the complete row, independent of the amplitude spectrum -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

theorem residual (p : (Y*Yᴴ).PosDef) (A : Op μ) (B : Op κ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    gap t * ‖solve (Y*Yᴴ) (Yᴴ*Y) t (A*Y-Y*B)‖ ≤ ‖A‖+‖B‖ := by
  have q := posSemidef_conjTranspose_mul_self Y
  have w := solves (sum_pd p q) (Set.Ioo_subset_Icc_self h)
  rw [solve_sub]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (gap_pos h).le).trans
  rw [mul_add]
  refine add_le_add (factored p.posSemidef h (w (A*Y))) ?_
  have u := congrArg Matrix.conjTranspose (w (Y*B))
  rw [adj p.isHermitian q.isHermitian,conjTranspose_mul] at u
  have l := factored (Y := Yᴴ) q h (by
    rw [conjTranspose_conjTranspose];exact u :
      sides (Yᴴ*Y) (Yᴴᴴ*Yᴴ) t (solve (Y*Yᴴ) (Yᴴ*Y) t (Y*B))ᴴ = Bᴴ*Yᴴ)
  rwa [l2_opNorm_conjTranspose,l2_opNorm_conjTranspose] at l

end Gibbs.Shift
