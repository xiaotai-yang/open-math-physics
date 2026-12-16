import Gibbs.Loewner.Kernel

/-! # A resolvent identity with rectangular intertwiners -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma pencil (X : Op μ) (Z : Op κ) (A : Matrix μ κ ℂ) (t : ℝ) :
    (t:ℂ) • (X*A-A*Z) = line X t * A - A * line Z t := by
  rw [line,line,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_sub]
  abel

lemma variation (p : X.PosDef) (q : Z.PosDef) (A : Matrix μ κ ℂ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    (t:ℂ) • integrand X Z (X*A-A*Z) t = A * resolvent Z t - resolvent X t * A := by
  rw [integrand,←Matrix.smul_mul,←Matrix.mul_smul,pencil,Matrix.mul_sub,
    ←Matrix.mul_assoc,left p h,Matrix.one_mul,Matrix.sub_mul,←Matrix.mul_assoc,
    Matrix.mul_assoc _ (line Z t),right q h,Matrix.mul_one]

lemma one (t : ℝ) : resolvent (1:Op μ) t = 1 := by
  rw [resolvent,line,←add_smul,Complex.ofReal_sub,Complex.ofReal_one,
    sub_add_cancel,one_smul,inv_one]

lemma primitive (p : X.PosDef) (h : t ∈ Set.Icc (0:ℝ) 1) :
    (t:ℂ) • integrand X 1 (X-1) t = 1-resolvent X t := by
  simpa only [mul_one,one_mul,one] using variation p (PosDef.one (n:=μ)) (1:Op μ) h

end Gibbs.Loewner
