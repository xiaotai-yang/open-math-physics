import Gibbs.Fourier.Bilinear
import Gibbs.CKG.Generator

/-!
# Spectral components of the actual CKG seed

One label is used for each ordered pair of eigenvectors. Equal Bohr
frequencies remain equal in every coefficient and need no separate case.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs

namespace Energy
open CKG.Modes
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Energy ι) (P : Op ι)

def modes : CKG.Modes ι :=
  ⟨ι × ι, inferInstance, fun x => D.E x.1 - D.E x.2,
    fun x => D.fromBasis (Matrix.single x.1 x.2 (D.toBasis P x.1 x.2))⟩

lemma modes_signal (t : ℝ) : (D.modes P).signal t = D.rotate t P := by
  apply D.toBasis_injective
  ext i j : 1
  rw [rotate_coord, signal, toBasis_sum, Matrix.sum_apply]
  change (∑ x : ι × ι, D.toBasis
    (phase (D.E x.1 - D.E x.2) t •
      D.fromBasis (Matrix.single x.1 x.2 (D.toBasis P x.1 x.2))) i j) = _
  simp only [toBasis_smul, to_from, Matrix.smul_single, Matrix.single_apply,
    Fintype.sum_prod_type, ite_and, sum_ite_irrel, sum_const_zero,
    Fintype.sum_ite_eq', smul_eq_mul]

lemma modes_form (k : ℝ → ℝ → ℂ) (A : Op ι) (j l : ι) :
    D.toBasis (form k (D.modes P) (D.modes P) A) j l =
      ∑ i, ∑ m, k (D.E i - D.E j) (D.E m - D.E l) *
        (star (D.toBasis P i j) * D.toBasis A i m * D.toBasis P m l) := by
  let T := fun x : ι × ι => D.fromBasis (Matrix.single x.1 x.2 (D.toBasis P x.1 x.2))
  let ω := fun x : ι × ι => D.E x.1 - D.E x.2
  change D.toBasis (∑ x : ι × ι, ∑ y : ι × ι, k (ω x) (ω y) •
    ((T x)ᴴ * A * T y)) j l = _
  simp only [toBasis_sum, toBasis_smul, toBasis_mul, toBasis_star, T, ω, to_from,
    Matrix.conjTranspose_single, Matrix.single_mul_mul_single, Matrix.smul_single,
    Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and,
    sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq', smul_eq_mul]

lemma modes_gain (A : Op ι) :
    D.toBasis (CKG.Modes.pair CKG.coeff (D.modes P) (D.modes P) A) =
      CKG.gain D.E (D.toBasis P) (D.toBasis A) := by
  ext j l : 1
  rw [pair_form, modes_form, CKG.gain_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun m _ => ?_
  unfold CKG.entry
  ring

lemma modes_identity (k : ℝ → ℝ → ℂ) (j l : ι) :
    D.toBasis (form k (D.modes P) (D.modes P) 1) j l =
      ∑ i, k (D.E i - D.E j) (D.E i - D.E l) *
        (star (D.toBasis P i j) * D.toBasis P i l) := by
  rw [modes_form, toBasis_one]
  simp [Matrix.one_apply]

end Energy
end Gibbs
