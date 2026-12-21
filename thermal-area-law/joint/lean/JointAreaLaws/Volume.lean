import JointAreaLaws.Domination
import Mathlib.Analysis.MeanInequalities

/-!
The determinant inequality for a product of rectangular matrices. We use
the n-dimensional volume of the columns, so the dimensions of the intermediate
spaces can vary without padding. No full-rank assumption is needed.
-/
noncomputable section
namespace JointAreaLaws

open Matrix CkgGap Gibbs Real Finset
open scoped ComplexOrder MatrixOrder

variable {m k n : Type} [Fintype m] [Fintype k] [Fintype n] [DecidableEq n]

def volume (A : Matrix m n ℂ) := √‖(Aᴴ * A).det‖

theorem volume_square (A : Op n) : volume A = ‖A.det‖ := by
  rw [volume, det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, sqrt_sq (norm_nonneg _)]

theorem gram_det [Nonempty n] (A : Matrix m n ℂ) :
    ‖(Aᴴ * A).det‖ ≤ (matHsNormSq A / Fintype.card n) ^ Fintype.card n := by
  let h := posSemidef_conjTranspose_mul_self A
  let x := h.1.eigenvalues
  have hx : ∀ i, 0 ≤ x i := h.eigenvalues_nonneg
  have htr : matHsNormSq A = ∑ i, x i := by
    rw [matHsNormSq, matInner, h.1.trace_eq_sum_eigenvalues, Complex.re_sum]
    rfl
  have hd : ‖(Aᴴ * A).det‖ = ∏ i, x i := by
    rw [h.1.det_eq_prod_eigenvalues, norm_prod]
    exact prod_congr rfl fun i _ => (Complex.norm_real _).trans (Real.norm_of_nonneg (hx i))
  rw [hd,htr]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : n => (1:ℝ)) x
    (fun _ _ => zero_le_one) (by simp [Fintype.card_pos]) (fun i _ => hx i)
  simp only [rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at hg
  have hn : 0 ≤ ∏ i, x i := prod_nonneg fun i _ => hx i
  have e := pow_le_pow_left₀ (rpow_nonneg hn _) hg (Fintype.card n)
  rwa [rpow_inv_natCast_pow hn Fintype.card_ne_zero] at e

theorem volume_bound [Nonempty n] (A : Matrix m n ℂ) :
    volume A ≤ (matHsNorm A / √(Fintype.card n : ℝ)) ^ Fintype.card n := by
  have h := matHsNorm_nonneg A
  rw [volume, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, div_pow, matHsNorm_sq,
    Real.sq_sqrt (by positivity)]
  exact gram_det A

theorem volume_factor (A : Matrix m k ℂ) (B : Op k) [DecidableEq k] :
    volume (A * B) = volume A * ‖B.det‖ := by
  rw [volume, volume, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ Aᴴ A,
    det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star,
    mul_comm ‖B.det‖, mul_assoc, ← sq, sqrt_mul (norm_nonneg _), sqrt_sq (norm_nonneg _)]

/-- Compression to the column space. A polar factor suffices because the
domain matrix has independent columns. -/
theorem orthogonalize (B : Matrix k n ℂ) (h : Function.Injective B.mulVec) :
    ∃ (U : Matrix k n ℂ) (P : Op n), Uᴴ * U = 1 ∧ B = U * P := by
  have hp := PosDef.conjTranspose_mul_self B h
  let P := hermFn hp.1 sqrt
  have hP : P.PosDef := pd_root hp
  let Q := hermFn hP.1 (·⁻¹)
  have hQ : Q.IsHermitian := hermFn_isHermitian _ _
  have he : Bᴴ * B = P * P := (hermFn_sqrt_sq hp.posSemidef).symm
  have pq : P * Q = 1 := hermFn_inv_mul hP
  have qp : Q * P = 1 := mul_hermFn_inv hP
  refine ⟨B * Q,P,?_,by rw [Matrix.mul_assoc,qp,Matrix.mul_one]⟩
  rw [conjTranspose_mul,hQ.eq,← Matrix.mul_assoc,Matrix.mul_assoc Q Bᴴ B,he,
    ← Matrix.mul_assoc Q P P,qp,one_mul,pq]

theorem volume_mul [DecidableEq m] [DecidableEq k] [Nonempty n]
    (A : Matrix m k ℂ) (B : Matrix k n ℂ) :
    volume (A * B) ≤ (matHsNorm A / √(Fintype.card n : ℝ)) ^ Fintype.card n * volume B := by
  by_cases hz : ((A * B)ᴴ * (A * B)).det = 0
  · rw [volume, hz, norm_zero, sqrt_zero]
    have := matHsNorm_nonneg A
    unfold volume
    positivity
  have hi := mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
  have hinj : Function.Injective B.mulVec := by
    intro x y hxy
    apply hi
    simp only [← mulVec_mulVec, hxy]
  obtain ⟨U,P,hu,rfl⟩ := orthogonalize B hinj
  have hnorm : opNorm U = 1 := by
    have e := opNorm_conjTranspose_mul_self U
    rw [hu,opNorm_one] at e
    nlinarith [opNorm_nonneg U]
  have hU : volume U = 1 := by simp [volume,hu]
  have hle := matHsNorm_mul_le_hsNorm_mul_opNorm A U
  rw [hnorm,mul_one] at hle
  rw [← Matrix.mul_assoc,volume_factor,volume_factor,hU,one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (volume_bound _).trans (pow_le_pow_left₀
    (div_nonneg (matHsNorm_nonneg _) (sqrt_nonneg _)) ?_ _)
  exact div_le_div_of_nonneg_right hle (sqrt_nonneg _)

theorem det_product [DecidableEq k] [Nonempty n]
    (A : Matrix n k ℂ) (B : Matrix k n ℂ) :
    ‖(A * B).det‖ ≤ (matHsNorm A * matHsNorm B / (Fintype.card n : ℝ)) ^ Fintype.card n := by
  rw [← volume_square]
  refine (volume_mul A B).trans ?_
  have h := matHsNorm_nonneg A
  refine (mul_le_mul_of_nonneg_left (volume_bound B) (by positivity :
    0 ≤ (matHsNorm A / √(Fintype.card n:ℝ))^Fintype.card n)).trans_eq ?_
  rw [← mul_pow,div_mul_div_comm,mul_self_sqrt (by positivity)]

end JointAreaLaws
