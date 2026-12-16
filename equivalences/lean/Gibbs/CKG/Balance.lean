import Gibbs.CKG.Drift

/-!
# KMS detailed balance without a commutation hypothesis on the seed

Frequency reflection is used only in the gain. The two loss terms are
separately symmetric by the drift equation.
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs
variable {ι : Type*} [Fintype ι]

def kms (S A B : Op ι) := trace (Aᴴ * (S * B * S))

lemma kms_sub_left (S A B C : Op ι) : kms S (A-B) C = kms S A C - kms S B C := by
  simp only [kms, conjTranspose_sub, Matrix.sub_mul, trace_sub]

lemma kms_sub_right (S A B C : Op ι) : kms S A (B-C) = kms S A B - kms S A C := by
  simp only [kms, Matrix.mul_sub, Matrix.sub_mul, trace_sub]

namespace CKG

variable (E : ι → ℝ) (P : Op ι)

omit [Fintype ι] in
lemma reflection_weight (i j k l : ι) :
    w E i * w E k * (coeff (E j - E i) (E l - E k) : ℂ) =
      w E j * w E l * (coeff (E i - E j) (E k - E l) : ℂ) := by
  rw [← neg_sub (E i) (E j), ← neg_sub (E k) (E l), reflect_coeff, Complex.ofReal_mul,
    ← mul_assoc]
  congr 1
  simp only [w, ← Complex.ofReal_mul, ← exp_add]
  congr 2
  ring

omit [Fintype ι] in
lemma entry_balance (hP : P.IsHermitian) (i j k l : ι) :
    w E j * w E l * entry E P j l i k =
      w E i * w E k * star (entry E P i k j l) := by
  unfold entry
  rw [StarMul.star_mul, StarMul.star_mul, star_star, hP.apply k l, hP.apply j i,
    mul_comm _ (star ((coeff _ _ : ℝ) : ℂ))]
  have h (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
  rw [h, ← mul_assoc, ← mul_assoc, reflection_weight]
  ring

variable [DecidableEq ι]

lemma kms_entries (A B : Op ι) :
    kms (W E) A B =
      ∑ x : ι × ι, star (A x.1 x.2) * (w E x.1 * w E x.2) * B x.1 x.2 := by
  rw [kms, trace_pair, sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, W, mul_diagonal, diagonal_mul]
  ring

lemma gain_balance (hP : P.IsHermitian) (A B : Op ι) :
    kms (W E) A (gain E P B) = kms (W E) (gain E P A) B := by
  rw [kms_entries, kms_entries]
  simp only [gain_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun ⟨j,l⟩ _ => sum_congr rfl fun ⟨i,k⟩ _ => ?_
  rw [StarMul.star_mul]
  linear_combination (star (A j l) * B i k) * entry_balance E P hP i j k l

lemma left_balance (A B : Op ι) :
    kms (W E) A ((drift E P)ᴴ * B) = kms (W E) ((drift E P)ᴴ * A) B := by
  unfold kms
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc (W E),
    ← drift_balance]
  simp only [Matrix.mul_assoc]

lemma right_balance (A B : Op ι) :
    kms (W E) A (B * drift E P) = kms (W E) (A * drift E P) B := by
  unfold kms
  rw [conjTranspose_mul, Matrix.mul_assoc (W E), Matrix.mul_assoc B,
    drift_balance, ← trace_mul_cycle Aᴴ (W E * B * W E) (drift E P)ᴴ]
  simp only [Matrix.mul_assoc]

theorem seed_balance (hP : P.IsHermitian) (A B : Op ι) :
    kms (W E) A (seed E P B) = kms (W E) (seed E P A) B := by
  simp only [seed_apply, kms_sub_left, kms_sub_right, gain_balance E P hP, left_balance,
    right_balance]

lemma seed_stationary (hP : P.IsHermitian) (A : Op ι) :
    trace (W E * W E * seed E P A) = 0 := by
  have k := seed_balance E P hP 1 A
  rw [seed_unital, kms, kms, conjTranspose_one, one_mul, conjTranspose_zero, zero_mul,
    trace_zero, trace_mul_cycle] at k
  exact k

end CKG
end Gibbs
