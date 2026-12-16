import Gibbs.Shift.Maximum

/-! # Completing a square gives a sharp Sylvester bound -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Shift
open Alignment Double Loewner CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {S A G D M X U : Op μ} {T B H F : Op κ}
  {Y Z W P Q : Matrix μ κ ℂ} {s t a b c d u r : ℝ}
  {L : Energy μ} {R : Energy κ}

omit [DecidableEq μ] [DecidableEq κ] in
lemma expand_square (A : Op μ) (W Y : Matrix μ κ ℂ) (a : ℝ) :
    (A-(a:ℂ) • (W*Yᴴ)) * (A-(a:ℂ) • (W*Yᴴ))ᴴ =
      A*Aᴴ - (a:ℂ) • (A*Y*Wᴴ + W*(A*Y)ᴴ) + ((a^2:ℝ):ℂ) • (W*(Yᴴ*Y)*Wᴴ) := by
  simp only [conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_mul,conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,smul_sub,smul_add,smul_smul,
    Complex.ofReal_mul,sq]
  abel

omit [DecidableEq μ] [DecidableEq κ] in
lemma polarized (p : S.IsHermitian) (q : T.IsHermitian) (W : Matrix μ κ ℂ) (t : ℝ) :
    sides S T t W*Wᴴ + W*(sides S T t W)ᴴ =
      ((2*(1-t):ℝ):ℂ) • (W*Wᴴ) +
      (t:ℂ) • (S*(W*Wᴴ)+(W*Wᴴ)*S) + ((2*t:ℝ):ℂ) • (W*T*Wᴴ) := by
  rw [adj p q]
  simp only [sides,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,smul_add,Complex.ofReal_mul,Complex.ofReal_ofNat,SemigroupAction.mul_smul,two_smul]
  abel

end Gibbs.Shift
