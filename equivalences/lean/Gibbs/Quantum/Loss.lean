import Gibbs.Quantum.Positive

/-!
# Completing one square proves positivity

If L(A) = J(A) − B† A − A B with J positive, then
s⁻¹ A + L(A) + s B† A B = J(A) + s⁻¹ (1−sB)† A (1−sB).
This gives a positive flow for L by taking s down to zero.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def sandwich (B : Op ι) : Generator ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Bᴴ * A * B
      map_add' := by intro A C; rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intro z A; rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

@[simp] lemma sandwich_apply (B A : Op ι) : sandwich B A = Bᴴ * A * B := rfl

/-- The drift B removed from L leaves a positive gain map. -/
def HasLoss (L : Generator ι) (B : Op ι) : Prop :=
  ∀ A, A.PosSemidef → (L A + Bᴴ * A + A * B).PosSemidef

lemma HasLoss.of_kraus [Fintype κ] {L : Generator ι} {B : Op ι} (F : κ → Op ι)
    (h : ∀ A, L A = (∑ n, (F n)ᴴ * A * F n) - Bᴴ * A - A * B) : HasLoss L B := by
  intro A hA
  rw [h, add_right_comm, sub_add_cancel, sub_add_cancel, ← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun n _ => (hA.conjTranspose_mul_mul_same (F n)).nonneg

lemma HasLoss.sum [Fintype κ] {L : κ → Generator ι} {B : κ → Op ι}
    (h : ∀ k, HasLoss (L k) (B k)) : HasLoss (∑ k, L k) (∑ k, B k) := by
  intro A hA
  rw [ContinuousLinearMap.sum_apply, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum,
    ← sum_add_distrib, ← sum_add_distrib, ← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun k _ => (h k A hA).nonneg

lemma square_expansion (B A : Op ι) {s : ℝ} (hs : 0 < s) :
    (↑(s⁻¹) : ℂ) • ((1 - (s : ℂ) • B)ᴴ * A * (1 - (s : ℂ) • B)) =
      (↑(s⁻¹) : ℂ) • A - A * B - Bᴴ * A + (s : ℂ) • (Bᴴ * A * B) := by
  have k : (↑(s⁻¹) : ℂ) * (s : ℂ) = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne',
    Complex.ofReal_one]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, Matrix.mul_smul,
    Matrix.smul_mul, smul_sub]
  simp only [← smul_assoc, smul_eq_mul, ← mul_assoc, k, one_mul, one_smul]
  abel

theorem HasLoss.flow {L : Generator ι} {B : Op ι} (h : HasLoss L B)
    {t : ℝ} (ht : 0 ≤ t) : Positive (flow L t) := by
  refine positive_of_approx (sandwich B) ?_ ht
  intro s hs A hA
  have p := (h A hA).add (psd_real_smul (inv_nonneg.mpr hs.le)
    (hA.conjTranspose_mul_mul_same (1 - (s : ℂ) • B)))
  rw [square_expansion B A hs] at p
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, sandwich_apply]
  convert p using 1
  abel

end Gibbs
