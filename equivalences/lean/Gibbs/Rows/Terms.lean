import Gibbs.Rows.Quarter

/-! # The transformed gain and both drift entries -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}

variable (D : Energy μ) (P A : Op μ) (i j : μ × μ)

lemma gain_piece :
    q D*((coeff (D.freq i) (D.freq j):ℂ) • ((D.piece i P)ᴴ * A * D.piece j P))*q D =
      gainC (D.freq i) (D.freq j) • ((D.piece i P)ᴴ * D.quarter A * D.piece j P) := by
  rw [Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,swap_left,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (D.piece j P),
    right_q,Matrix.mul_smul,smul_smul,smul_smul, factorQ_gain]
  simp only [Energy.quarter,q,Matrix.mul_assoc]

lemma left_piece :
    q D*((lossCoeff (D.freq j) (D.freq i)) • ((D.piece i P)ᴴ * D.piece j P)*A)*q D =
      kernelC (D.freq i) (D.freq j) • ((D.piece i P)ᴴ * D.piece j P * D.quarter A) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
    swap_left,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc (D.piece i P)ᴴ,
    left_q,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,smul_smul,smul_smul,
    mul_right_comm (lossCoeff _ _), factorQ_loss,swap_kernel]
  simp only [Energy.quarter,q,Matrix.mul_assoc]

lemma right_piece :
    q D*(A*(lossCoeff (D.freq i) (D.freq j) • ((D.piece i P)ᴴ * D.piece j P)))*q D =
      kernelC (D.freq i) (D.freq j) • (D.quarter A * ((D.piece i P)ᴴ * D.piece j P)) := by
  rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.mul_assoc,right_q,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
    ←Matrix.mul_assoc (D.piece i P)ᴴ,swap_right,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_smul,smul_smul,smul_smul,mul_right_comm (lossCoeff _ _), factorQ_loss]
  simp only [Energy.quarter,q,Matrix.mul_assoc]

end Rows
end Gibbs
