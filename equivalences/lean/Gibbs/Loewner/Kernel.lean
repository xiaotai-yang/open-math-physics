import Gibbs.Loewner.Integral

/-! # The polarized differential of the logarithm -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


def integrand (X : Op μ) (Z : Op κ) (A : Matrix μ κ ℂ) (t : ℝ) :=
  resolvent X t * A * resolvent Z t

def K (X : Op μ) (Z : Op κ) (A : Matrix μ κ ℂ) :=
  ∫ t in (0:ℝ)..1, integrand X Z A t

lemma cont (p : X.PosDef) (q : Z.PosDef) (A : Matrix μ κ ℂ) :
    ContinuousOn (integrand X Z A) (Set.uIcc (0:ℝ) 1) :=
  continuousOn_iff_continuous_restrict.mpr
    (((continuousOn_iff_continuous_restrict.mp (continuous p)).matrix_mul
      (continuous_const (y:=A))).matrix_mul (continuousOn_iff_continuous_restrict.mp (continuous q)))

lemma finite (p : X.PosDef) (q : Z.PosDef) (A : Matrix μ κ ℂ) :
    IntervalIntegrable (integrand X Z A) volume 0 1 :=
  (cont p q A).intervalIntegrable

lemma add (p : X.PosDef) (q : Z.PosDef) (A B : Matrix μ κ ℂ) :
    K X Z (A+B) = K X Z A + K X Z B := by
  rw [K,K,K,←intervalIntegral.integral_add (finite p q A) (finite p q B)]
  simp only [integrand,Matrix.mul_add,Matrix.add_mul]

lemma scale (X : Op μ) (Z : Op κ) (A : Matrix μ κ ℂ) (v : ℂ) :
    K X Z (v • A) = v • K X Z A := by
  simp only [K,integrand,Matrix.mul_smul,Matrix.smul_mul,intervalIntegral.integral_smul]

def lg (X : Op μ) := K X (1:Op μ) (X-1)

end Gibbs.Loewner
