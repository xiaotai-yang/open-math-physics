import Gibbs.Rows.Strip

/-! # Translating a Gaussian band by imaginary time -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

lemma shifted_bare (s u ν : ℝ) :
    bare u ν * exp (s*ν) = exp (s*u+s^2)*bare (u+2*s) ν := by
  rw [bare_eq,bare_eq,mul_assoc,←exp_add,mul_left_comm (exp (s*u+_)),←exp_add]
  ring_nf

lemma slide_band (D : Energy μ) (P : Op μ) (s u : ℝ) :
    D.slide s (band D P u) = (exp (s*u+s^2):ℂ) • band D P (u+2*s) := by
  rw [band,Energy.slide_sum,band,smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Energy.slide,Matrix.mul_smul,Matrix.smul_mul,Energy.power_piece,smul_smul,smul_smul,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,shifted_bare]

lemma piece_slide (D : Energy μ) (P : Op μ) (s : ℝ) (i : μ × μ) :
    D.piece i (D.slide s P) = D.slide s (D.piece i P) := by
  apply D.toBasis_injective
  ext j k : 1
  rw [Energy.piece_coord]
  change _ = Ordered.coeff D (D.slide s (D.piece i P)) (j,k)
  rw [Ordered.diag_shift,Ordered.coeff,Energy.piece_coord]
  split
  · subst i; exact Ordered.diag_shift D P s (j,k)
  simp

lemma band_slide (D : Energy μ) (P : Op μ) (s u : ℝ) :
    band D (D.slide s P) u = D.slide s (band D P u) := by
  rw [band,band,Energy.slide_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [piece_slide,Energy.slide,Energy.slide,Matrix.mul_smul,Matrix.smul_mul]

lemma tail_identity (D : Energy μ) (P : Op μ) (s u : ℝ) :
    band D P u = (exp (-s*u+s^2):ℂ) • band D (D.slide s P) (u-2*s) := by
  rw [band_slide,slide_band,sub_add_cancel,smul_smul,←Complex.ofReal_mul,←exp_add,
    show -s*u+s^2 + (s*(u-2*s)+s^2) = 0 by ring,exp_zero,Complex.ofReal_one,one_smul]

end Rows
end Gibbs
