import Gibbs.LogBound.Sylvester

/-! # Commutator of a positive square root bounded away from zero -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma bridge (k : (1:Op μ) ≤ X) (u : A.IsHermitian) :
    2*‖X*A-A*X‖ ≤ ‖X*X*A-A*(X*X)‖ := by
  have w : X.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (zero_le_one.trans k)).isHermitian
  have e : (Complex.I • (X*A-A*X)).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul,
      conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,w.eq,u.eq,←smul_neg,neg_sub]
  have y := sylvester k e
  rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add,norm_smul,norm_smul,Complex.norm_I,
    one_mul,one_mul,Matrix.mul_sub,Matrix.sub_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
    sub_add_sub_cancel,Matrix.mul_assoc A] at y
  exact y

lemma basic (h : R*R = 1 + X - Y) (k : (1:Op μ) ≤ R) (u : A.IsHermitian)
    (p : ‖X*A-A*X‖ ≤ x) (q : ‖Y*A-A*Y‖ ≤ y) :
    ‖R*A-A*R‖ ≤ (x+y)/2 := by
  rw [le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  apply (bridge k u).trans
  rw [h,Matrix.sub_mul,Matrix.add_mul,one_mul,Matrix.mul_sub,Matrix.mul_add,mul_one]
  have e : A+X*A-Y*A-(A+A*X-A*Y) = (X*A-A*X)-(Y*A-A*Y) := by abel
  rw [e]
  exact norm_sub_le_of_le p q

end Gibbs.LogBound
