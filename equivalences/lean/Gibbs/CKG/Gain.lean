import Gibbs.CKG.Gram
import Gibbs.Quantum.Flow

/-!
# Heisenberg gain in an arbitrary energy basis

The four-index coefficient retains all off-diagonal pairs of frequencies.
The finite Kraus representation is derived from the Gaussian Gram identity.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.CKG

variable {ι : Type*} [Fintype ι]
variable (E : ι → ℝ) (P : Op ι)

def entry (j l i k : ι) : ℂ :=
  (coeff (E i - E j) (E k - E l) : ℂ) * (star (P i j) * P k l)

def gain (A : Op ι) : Op ι := Matrix.of fun j l =>
  ∑ x : ι × ι, entry E P j l x.1 x.2 * A x.1 x.2

lemma gain_apply (A : Op ι) (j l : ι) :
    gain E P A j l = ∑ x : ι × ι, entry E P j l x.1 x.2 * A x.1 x.2 := rfl

lemma gain_add (A B : Op ι) : gain E P (A+B) = gain E P A + gain E P B := by
  ext i j : 1
  simp only [gain_apply, add_apply, mul_add, sum_add_distrib]

lemma gain_smul (z : ℂ) (A : Op ι) : gain E P (z • A) = z • gain E P A := by
  ext i j : 1
  simp only [gain_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma sandwich_entry (R A : Op ι) (j l : ι) :
    (Rᴴ * A * R) j l =
      ∑ x : ι × ι, (star (R x.1 j) * R x.2 l) * A x.1 x.2 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, Matrix.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- A single list of jump matrices works simultaneously for every input. -/
theorem gain_kraus :
    ∃ F : ι × ι → Op ι, ∀ A, gain E P A = ∑ n, (F n)ᴴ * A * F n := by
  let ν : ι × ι → ℝ := fun x => E x.1 - E x.2
  obtain ⟨R, hR⟩ := kernel_factor ν
  let F : ι × ι → Op ι := fun n => Matrix.of fun i j => P i j * R n (i,j)
  refine ⟨F, ?_⟩
  intro A
  ext j l : 1
  rw [gain_apply, Matrix.sum_apply]
  simp_rw [sandwich_entry]
  rw [sum_comm (f := fun n (x : ι × ι) =>
    (star (F n x.1 j) * F n x.2 l) * A x.1 x.2)]
  refine sum_congr rfl fun ⟨i,k⟩ _ => ?_
  have h := congrArg (fun M : Op (ι × ι) => M (i,j) (k,l)) hR
  simp only [kernel, gram, of_apply, ν, Matrix.mul_apply, conjTranspose_apply] at h
  rw [entry, h, Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  simp only [F, of_apply, StarMul.star_mul]
  ring

lemma gain_psd (A : Op ι) (h : A.PosSemidef) : (gain E P A).PosSemidef := by
  obtain ⟨F, hF⟩ := gain_kraus E P
  rw [hF, ← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun i _ => (h.conjTranspose_mul_mul_same (F i)).nonneg

variable [DecidableEq ι]

def mass : Op ι := gain E P 1

lemma mass_hermitian : (mass E P).IsHermitian :=
  (gain_psd E P _ Matrix.PosSemidef.one).isHermitian

end Gibbs.CKG
