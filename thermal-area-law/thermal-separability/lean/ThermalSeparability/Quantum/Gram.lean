import ThermalSeparability.Statements
import JointAreaLaws.Mixed

/-! A pure state reduced to selected indices is a rectangular Gram
matrix. This gives trace bounds without an extra factor from the indices
which were traced out. -/
noncomputable section
namespace ThermalSeparability
open Matrix Finset Gibbs JointAreaLaws CkgGap Real
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def gram (V : Matrix α β ℂ) : Op α := V * Vᴴ

theorem gram_trace (V : Matrix α β ℂ) :
    (gram V).trace.re = matHsNorm V ^ 2 := by
  rw [gram,trace_mul_comm,matHsNorm_sq]
  rfl

omit [Fintype α] in
theorem gram_iso [DecidableEq β] (X : Matrix α β ℂ) {V : Matrix β γ ℂ}
    (h : V * Vᴴ = 1) : gram (X * V) = gram X := by
  rw [gram,conjTranspose_mul, Matrix.mul_assoc,← Matrix.mul_assoc V,h,Matrix.one_mul]
  rfl

omit [Fintype α] in
theorem gram_equiv [DecidableEq β] {U : Op β}
    (hu : U ∈ unitaryGroup β ℂ) (X : Matrix α β ℂ) :
    gram (X * U) = gram X := gram_iso X (unitaryGroup_mul_conjTranspose hu)

theorem gram_rotate (U : Op α) (X : Matrix α β ℂ) :
    gram (U * X) = U * gram X * Uᴴ := by
  simp only [gram,conjTranspose_mul, Matrix.mul_assoc]

theorem gram_norm (V : Matrix α β ℂ) [DecidableEq α] :
    trNorm (gram V) = matHsNorm V ^ 2 :=
  (trNorm_of_posSemidef (posSemidef_mul_conjTranspose_self _)).trans (gram_trace _)

theorem hs_diff (V W : Matrix α β ℂ) :
    matHsNorm (V-W)^2 = matHsNorm V^2 + matHsNorm W^2 - 2*(trace (Vᴴ*W)).re := by
  have h : (trace (Wᴴ*V)).re = (trace (Vᴴ*W)).re := by
    have he := trace_conjTranspose (Vᴴ*W)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at he
    rw [he,Complex.star_def,Complex.conj_re]
  simp only [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub,trace_sub,Complex.sub_re,h]
  ring

theorem hs_diff_unit (V W : Matrix α β ℂ) (hv : matHsNorm V = 1) (hw : matHsNorm W = 1) :
    matHsNorm (V-W)^2 = 2*(1-(trace (Vᴴ*W)).re) := by
  rw [hs_diff,hv,hw]
  ring

theorem tr_cross [DecidableEq α] (V W : Matrix α β ℂ) :
    trNorm (V * Wᴴ) ≤ matHsNorm V * matHsNorm W := by
  apply trNorm_le_of_forall_unitary
  intro U hU
  rw [← Matrix.mul_assoc]
  simpa only [matHsNorm_mul_unitary_left hU,matHsNorm_conjTranspose] using
    norm_trace_mul_le_hsNorm (U*V) Wᴴ

theorem gram_error [DecidableEq α] (V W : Matrix α β ℂ) :
    trNorm (gram V - gram W) ≤ (matHsNorm V + matHsNorm W)*matHsNorm (V-W) := by
  have h : gram V - gram W = V*(V-W)ᴴ + (V-W)*Wᴴ := by
    rw [gram,gram,conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [h]
  exact (trNorm_add_le _ _).trans ((add_le_add (tr_cross _ _) (tr_cross _ _)).trans_eq
    (by ring))

theorem tr_triangle [DecidableEq α] (X Y Z : Op α) :
    trNorm (X - Z) ≤ trNorm (X - Y) + trNorm (Y - Z) := by
  simpa only [sub_add_sub_cancel] using trNorm_add_le (X-Y) (Y-Z)

theorem tr_iso [DecidableEq α] {U : Op α} (hu : U ∈ unitaryGroup α ℂ) (X : Op α) :
    trNorm (U * X * Uᴴ) = trNorm X := by
  simpa only [schattenNorm_one] using
    (show schattenNorm 1 (U * X * Uᴴ) = schattenNorm 1 X by
      rw [schattenNorm_unitary_mul_right (unitaryGroup_conjTranspose hu),
          schattenNorm_unitary_mul_left hu])

theorem tr_iso_diff [DecidableEq α] {U : Op α} (hu : U ∈ unitaryGroup α ℂ) (X Y : Op α) :
    trNorm (U * X * Uᴴ - U * Y * Uᴴ) = trNorm (X-Y) := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub,tr_iso hu]

theorem hs_reindex (X : Matrix α β ℂ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ α) (f : κ ≃ β) :
    matHsNorm (X.submatrix e f) = matHsNorm X := by
  apply le_antisymm
  all_goals
    apply le_of_sq_le_sq _ (matHsNorm_nonneg _)
    simp only [matHsNorm_sq,matHsNormSq_eq_sum,submatrix_apply]
  · exact le_of_eq ((e.sum_comp (fun i => ∑ j, ‖X i (f j)‖ ^2)).trans
      (sum_congr rfl fun i _ => f.sum_comp (fun j => ‖X i j‖ ^2)))
  · exact ge_of_eq ((e.sum_comp (fun i => ∑ j, ‖X i (f j)‖ ^2)).trans
      (sum_congr rfl fun i _ => f.sum_comp (fun j => ‖X i j‖ ^2)))

theorem hs_one_of_gram {V : Matrix α β ℂ} {W : Matrix α γ ℂ}
    (h : gram V = gram W) (hw : matHsNorm W = 1) : matHsNorm V = 1 := by
  have he : matHsNorm V ^ 2 = 1 := by rw [← gram_trace,h,gram_trace,hw,one_pow]
  nlinarith [matHsNorm_nonneg V]

end ThermalSeparability
