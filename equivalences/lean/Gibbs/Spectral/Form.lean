import Gibbs.Conditioning.Logarithm
import Gibbs.Reference.MatrixAnalysis

/-!
# The normalized KMS form

Positivity and definiteness follow from the quarter-power sandwich.
The norm bound that is uniform in the Hilbert space dimension uses the
two half powers separately.
-/
noncomputable section
open Matrix Real CkgGap
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
namespace Gibbs.Energy
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Energy ι)

def form (A B : Op ι) := kms D.root A B / (D.Z:ℂ)

lemma form_star (A B : Op ι) : conj (D.form B A) = D.form A B := by
  have h : D.rootᴴ = D.root := by rw [← D.power_root,D.power_star]
  rw [form,form,map_div₀,Complex.conj_ofReal,kms,kms,← Complex.star_def,
    ← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,h]
  rw [Matrix.mul_assoc D.root,trace_mul_comm D.root]
  simp only [Matrix.mul_assoc]

lemma form_add_left (A B C : Op ι) : D.form (A+B) C = D.form A C + D.form B C := by
  simp only [form,kms,conjTranspose_add,Matrix.add_mul,trace_add,add_div]

lemma form_smul_left (A B : Op ι) (z : ℂ) : D.form (z • A) B = conj z * D.form A B := by
  rw [form,form,kms,kms,conjTranspose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
    Complex.star_def,mul_div_assoc]

lemma form_add (A B C : Op ι) : D.form A (B+C) = D.form A B + D.form A C := by
  simp only [form,kms,Matrix.add_mul,Matrix.mul_add,trace_add,add_div]

lemma form_smul (A B : Op ι) (z : ℂ) : D.form A (z • B) = z * D.form A B := by
  simp only [form,kms,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_div_assoc]

lemma form_sub (A B C : Op ι) : D.form A (B-C) = D.form A B - D.form A C := by
  rw [form,form,form,kms_sub_right,sub_div]

def quarter (A : Op ι) := D.power (-(1/4)) * A * D.power (-(1/4))

lemma quarter_inverse (A : Op ι) :
    D.power (1/4) * D.quarter A * D.power (1/4) = A := by
  rw [quarter,← Matrix.mul_assoc,← Matrix.mul_assoc,power_mul,add_neg_cancel,power_zero,one_mul,
    Matrix.mul_assoc,power_mul,neg_add_cancel,power_zero,mul_one]

lemma quarter_inner (A B : Op ι) :
    ((D.quarter A)ᴴ * D.quarter B).trace = kms D.root A B := by
  have e : D.power (-(1/4)) * D.power (-(1/4)) = D.root := by
    rw [power_mul,show -(1/4:ℝ) + -(1/4) = -(1/2) by norm_num,power_root]
  rw [quarter,quarter,conjTranspose_mul,conjTranspose_mul,power_star,Matrix.mul_assoc (D.power (-(1/4))),trace_mul_comm (D.power (-(1/4)))]
  simp only [Matrix.mul_assoc,e]
  rw [← Matrix.mul_assoc (D.power (-(1/4))) (D.power (-(1/4))),e]
  simp only [kms,Matrix.mul_assoc]

variable [Nonempty ι]

lemma form_one (A : Op ι) : D.form 1 A = D.gibbs.mean A := by
  rw [form,kms_one,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr D.Z_pos.ne')]

lemma form_nonneg (A : Op ι) : 0 ≤ (D.form A A).re := by
  rw [form,← quarter_inner,Complex.div_ofReal_re]
  exact div_nonneg (matHsNormSq_nonneg (D.quarter A)) D.Z_pos.le

lemma form_definite (A : Op ι) (h : D.form A A = 0) : A = 0 := by
  rw [form,← quarter_inner,div_eq_zero_iff] at h
  have p := trace_conjTranspose_mul_self_eq_zero_iff.mp
    (h.resolve_right (Complex.ofReal_ne_zero.mpr D.Z_pos.ne'))
  rw [← D.quarter_inverse A,p,Matrix.mul_zero,Matrix.zero_mul]

lemma root_sqHS : matHsNorm D.root ^ 2 = D.Z := by
  have h : D.rootᴴ = D.root := by rw [← D.power_root,D.power_star]
  rw [matHsNorm_sq,matHsNormSq,matInner,h,D.root_square,trace_smul,D.gibbs.trace_mat,
    smul_eq_mul,mul_one,Complex.ofReal_re]

lemma form_bound (A B : Op ι) : ‖D.form A B‖ ≤ ‖A‖*‖B‖ := by
  rw [form,norm_div,Complex.norm_real,Real.norm_of_nonneg D.Z_pos.le,div_le_iff₀ D.Z_pos,kms,
    Matrix.mul_assoc D.root B D.root,
    ← Matrix.mul_assoc Aᴴ D.root (B*D.root)]
  refine (norm_trace_mul_le_hsNorm _ _).trans ?_
  have v := mul_le_mul (matHsNorm_mul_le_opNorm_mul_hsNorm Aᴴ D.root)
    (matHsNorm_mul_le_opNorm_mul_hsNorm B D.root) (matHsNorm_nonneg _)
    (mul_nonneg (opNorm_nonneg _) (matHsNorm_nonneg _))
  rw [opNorm_conjTranspose,mul_mul_mul_comm,← sq,D.root_sqHS] at v
  exact v

lemma form_self_bound (A : Op ι) : √(D.form A A).re ≤ ‖A‖ := by
  exact (sqrt_le_iff.mpr ⟨norm_nonneg _,by rw [sq]; exact (Complex.re_le_norm _).trans (D.form_bound A A)⟩)

end Gibbs.Energy
