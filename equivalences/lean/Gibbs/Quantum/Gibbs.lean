import Gibbs.Quantum.Hellinger
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Gibbs states of arbitrary Hermitian matrices

The energy is dimensionless, so it includes the inverse temperature.  The
partition function defined by the spectrum agrees with the trace exponential.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma entry_le_norm (A : Op ι) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 :=
    (single_le_sum (f := fun k => ‖A k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ i)).trans (sum_col_le A j)
  exact le_of_sq_le_sq h (norm_nonneg _)

namespace State

variable (ρ : State ι)

@[simp] lemma mean_one : ρ.mean 1 = 1 := by simp [mean]
@[simp] lemma mean_zero : ρ.mean 0 = 0 := by simp [mean]
@[simp] lemma mean_smul (z : ℂ) (A : Op ι) : ρ.mean (z • A) = z * ρ.mean A := by
  simp [mean]
@[simp] lemma mean_add (A B : Op ι) : ρ.mean (A + B) = ρ.mean A + ρ.mean B := by
  simp [mean, Matrix.mul_add]
@[simp] lemma mean_diff (A B : Op ι) : ρ.mean (A - B) = ρ.mean A - ρ.mean B := by
  simp [mean, Matrix.mul_sub]
@[simp] lemma mean_neg (A : Op ι) : ρ.mean (-A) = -ρ.mean A := by
  simp [mean]

lemma mean_diag (A : Op ι) : ρ.mean A = ∑ i, (ρ.p i : ℂ) * (ρ.Uᴴ * (A * ρ.U)) i i := by
  rw [mean, mat, eval, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc, Matrix.trace, Matrix.diag_apply, diagonal_mul, id]

lemma mean_bound (A : Op ι) : ‖ρ.mean A‖ ≤ ‖A‖ := by
  rw [mean_diag]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ρ.p i * ‖A‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ρ.pos i)]
      exact mul_le_mul_of_nonneg_left ((entry_le_norm (ρ.mixed ρ A) i i).trans_eq
        (ρ.norm_mixed ρ A)) (ρ.pos i)
    _ = _ := by rw [← sum_mul, ρ.sum, one_mul]

end State

/-- The choice of eigenbasis is arbitrary within each eigenspace. -/
structure Energy (ι : Type*) [Fintype ι] [DecidableEq ι] where
  U : Op ι
  unit : U ∈ unitary (Op ι)
  E : ι → ℝ

/-- Also defined for complex perturbations. -/
def partition (A : Op ι) : ℂ := trace (NormedSpace.exp (-A))

namespace Energy

def ofHermitian (A : Op ι) (h : A.IsHermitian) : Energy ι :=
  ⟨h.eigenvectorUnitary, h.eigenvectorUnitary.property, h.eigenvalues⟩

variable (D : Energy ι)
def mat : Op ι := D.U * diagonal (fun i => (D.E i : ℂ)) * D.Uᴴ

@[simp] lemma ofHermitian_mat (A : Op ι) (h : A.IsHermitian) : (ofHermitian A h).mat = A :=
  h.spectral_theorem.symm

@[simp] lemma star_mul_U : D.Uᴴ * D.U = 1 := D.unit.1
@[simp] lemma U_mul_star : D.U * D.Uᴴ = 1 := D.unit.2

lemma hermitian : D.mat.IsHermitian := by
  unfold IsHermitian mat
  simp [Matrix.mul_assoc, show star (fun i => (D.E i : ℂ)) = (fun i => (D.E i : ℂ)) by
    funext i; simp]

lemma energy_bound (i : ι) : |D.E i| ≤ ‖D.mat‖ := by
  let A : Op ι := diagonal (fun j => (D.E j : ℂ))
  have h := entry_le_norm A i i
  rw [show A i i = (D.E i : ℂ) by simp [A], Complex.norm_real, Real.norm_eq_abs] at h
  rw [mat, CStarRing.norm_mul_mem_unitary _ (show D.Uᴴ ∈ unitary (Op ι) from
    Unitary.star_mem D.unit), CStarRing.norm_mem_unitary_mul _ D.unit]
  exact h

def Z : ℝ := ∑ i, exp (-D.E i)

lemma exp_diagonalization :
    NormedSpace.exp (-D.mat) =
      D.U * diagonal (fun i => (exp (-D.E i) : ℂ)) * D.Uᴴ := by
  let u : (Op ι)ˣ := ⟨D.U, D.Uᴴ, D.U_mul_star, D.star_mul_U⟩
  rw [mat, ← Matrix.neg_mul, ← Matrix.mul_neg, diagonal_neg]
  change NormedSpace.exp ((↑u : Op ι) * diagonal (fun i => -(D.E i : ℂ)) * ↑u⁻¹) = _
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 3
  funext i
  simp [Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]

lemma partition_mat : partition D.mat = (D.Z : ℂ) := by
  rw [partition, exp_diagonalization, trace_mul_cycle, star_mul_U, one_mul, trace_diagonal,
    Z, Complex.ofReal_sum]

variable [Nonempty ι]

lemma Z_pos : 0 < D.Z := sum_pos (fun _ _ => exp_pos _) univ_nonempty

lemma partition_ne : partition D.mat ≠ 0 := by
  rw [partition_mat]
  exact_mod_cast D.Z_pos.ne'

def gibbs : State ι where
  U := D.U
  unit := D.unit
  p i := exp (-D.E i) / D.Z
  pos i := (div_pos (exp_pos _) D.Z_pos).le
  sum := by rw [← sum_div, ← Z, div_self D.Z_pos.ne']

lemma faithful : D.gibbs.Faithful := fun _ => div_pos (exp_pos _) D.Z_pos

lemma boltzmann : (D.Z : ℂ) • D.gibbs.mat = NormedSpace.exp (-D.mat) := by
  rw [exp_diagonalization, State.mat, State.eval, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← diagonal_smul]
  congr 3
  funext i
  simp only [Pi.smul_apply, id_eq, smul_eq_mul, gibbs, Complex.ofReal_div]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne')

@[simp] lemma log_gibbs (i : ι) : log (D.gibbs.p i) = -D.E i - log D.Z := by
  rw [gibbs, log_div (exp_pos _).ne' D.Z_pos.ne', log_exp]

lemma log_Z_le : log D.Z ≤ log (Fintype.card ι) + ‖D.mat‖ := by
  calc
    _ ≤ log (∑ _i : ι, exp ‖D.mat‖) := by
      apply log_le_log D.Z_pos
      exact sum_le_sum fun i _ => exp_le_exp.mpr
        ((neg_le_abs _).trans (D.energy_bound i))
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, log_mul (by positivity) (exp_pos _).ne', log_exp]

/-- A uniform extensive starting bound, with no diagonal constraint on ρ. -/
theorem entropy_bound (ρ : State ι) :
    ρ.entropy D.gibbs ≤ log (Fintype.card ι) + 2 * ‖D.mat‖ := by
  apply ρ.entropy_upper
  intro j
  rw [log_gibbs]
  linarith [D.log_Z_le, (le_abs_self _).trans (D.energy_bound j)]

end Energy
end Gibbs
