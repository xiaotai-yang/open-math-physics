import Gibbs.Quantum.State

/-!
# Matrix elements in two bases
The overlap matrix is unitary. Every column and every row of a contraction has
squared length at most one, even if the row and column bases differ.
-/
noncomputable section
open Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_col_le (M : Op ι) (i : ι) : (∑ j, ‖M j i‖ ^ 2) ≤ ‖M‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single i (1 : ℂ))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [EuclideanSpace.norm_sq_eq] at h₂
  simpa [EuclideanSpace.single, Matrix.mulVec_single, Matrix.col] using h₂

lemma sum_row_le (M : Op ι) (i : ι) : (∑ j, ‖M i j‖ ^ 2) ≤ ‖M‖ ^ 2 := by
  simpa only [conjTranspose_apply, norm_star, l2_opNorm_conjTranspose] using sum_col_le Mᴴ i

lemma sum_col_unitary (M : Op ι) (h : M ∈ unitary (Op ι)) (i : ι) :
    ∑ j, ‖M j i‖ ^ 2 = (1 : ℝ) := by
  have e : Mᴴ * M = 1 := h.1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  calc
    _ = (Mᴴ * M) i i := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    _ = _ := by rw [e, one_apply_eq]

lemma sum_row_unitary (M : Op ι) (h : M ∈ unitary (Op ι)) (i : ι) :
    ∑ j, ‖M i j‖ ^ 2 = (1 : ℝ) := by
  simpa only [conjTranspose_apply, norm_star] using sum_col_unitary Mᴴ (Unitary.star_mem h) i

omit [DecidableEq ι] in
lemma trace_pair (M N : Op ι) : trace (M * N) = ∑ i, ∑ j, M i j * N j i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

namespace State
variable (ρ σ : State ι)

lemma U_cancel (M : Op ι) : ρ.U * (ρ.Uᴴ * M) = M := by
  rw [← Matrix.mul_assoc, U_mul_star, one_mul]

lemma overlap_unitary : ρ.overlap σ ∈ unitary (Op ι) :=
  (unitary (Op ι)).mul_mem (Unitary.star_mem ρ.unit) σ.unit

@[simp] lemma overlap_row (i : ι) : ∑ j, ‖ρ.overlap σ i j‖ ^ 2 = (1 : ℝ) :=
  sum_row_unitary _ (ρ.overlap_unitary σ) i

@[simp] lemma overlap_col (j : ι) : ∑ i, ‖ρ.overlap σ i j‖ ^ 2 = (1 : ℝ) :=
  sum_col_unitary _ (ρ.overlap_unitary σ) j

lemma weighted_row (f : ι → ℝ) :
    ∑ i, ∑ j, f i * ‖ρ.overlap σ i j‖ ^ 2 = ∑ i, f i := by
  simp only [← Finset.mul_sum, overlap_row, mul_one]

lemma weighted_col (f : ι → ℝ) :
    ∑ i, ∑ j, f j * ‖ρ.overlap σ i j‖ ^ 2 = ∑ j, f j := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, overlap_col, mul_one]

def mixed (A : Op ι) : Op ι := σ.Uᴴ * (A * ρ.U)

lemma norm_mixed (A : Op ι) : ‖ρ.mixed σ A‖ = ‖A‖ := by
  unfold mixed
  rw [CStarRing.norm_mem_unitary_mul _ (show σ.Uᴴ ∈ unitary (Op ι) from
      Unitary.star_mem σ.unit), CStarRing.norm_mul_mem_unitary A ρ.unit]

lemma trace_mixed (M A : Op ι) :
    trace (M * A) = trace ((ρ.Uᴴ * (M * σ.U)) * ρ.mixed σ A) := by
  unfold mixed
  simp only [Matrix.mul_assoc, U_cancel]
  rw [trace_mul_comm ρ.Uᴴ]
  simp only [Matrix.mul_assoc, U_mul_star, mul_one]

/-- Polarization of the difference of expectations. -/
lemma mean_sub (A : Op ι) :
    ρ.mean A - σ.mean A =
      ∑ i, ∑ j, ((ρ.p i - σ.p j : ℝ) : ℂ) * ρ.overlap σ i j * ρ.mixed σ A j i := by
  rw [mean, mean, ← Matrix.trace_sub, ← Matrix.sub_mul, trace_mixed ρ σ,
    mat, mat, Matrix.sub_mul, Matrix.mul_sub, eval_overlap, overlap_eval, trace_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Complex.ofReal_sub, id]
  ring

/-- The usual Umegaki expression. The second argument will be faithful, or
the first state supported in the second, in all entropy inequalities below. -/
def entropy (ρ σ : State ι) : ℝ :=
  (ρ.mean (ρ.eval Real.log - σ.eval Real.log)).re

lemma entropy_spectral : ρ.entropy σ =
    ∑ i, ∑ j, ρ.p i * (Real.log (ρ.p i) - Real.log (σ.p j)) * ‖ρ.overlap σ i j‖ ^ 2 := by
  unfold entropy mean mat
  rw [trace_mixed ρ σ, eval_overlap, trace_pair]
  unfold mixed
  rw [Matrix.sub_mul, Matrix.mul_sub, overlap_eval, eval_overlap, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e : σ.overlap ρ j i = star (ρ.overlap σ i j) := by
    rw [← Matrix.conjTranspose_apply]
    simp only [overlap, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, id, e]
  have z := Complex.mul_conj (ρ.overlap σ i j)
  rw [Complex.normSq_eq_norm_sq, ← Complex.star_def] at z
  generalize ρ.overlap σ i j = w at z ⊢
  rw [show ((ρ.p i : ℂ) * w * (star w * (Real.log (ρ.p i) : ℂ) -
      (Real.log (σ.p j) : ℂ) * star w)) =
    (ρ.p i : ℂ) * ((Real.log (ρ.p i) : ℂ) - (Real.log (σ.p j) : ℂ)) * (w * star w)
    by ring, z]
  norm_cast

end State
end Gibbs
