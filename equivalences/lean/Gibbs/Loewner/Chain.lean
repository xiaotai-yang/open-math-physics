import Gibbs.Loewner.Difference

/-! # The exact divided difference of the matrix logarithm -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma divided (p : X.PosDef) (q : Z.PosDef) (A : Matrix μ κ ℂ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    integrand X Z (X*A-A*Z) t =
      integrand X (1:Op μ) (X-1) t * A - A * integrand Z (1:Op κ) (Z-1) t := by
  by_cases e : t = 0
  · subst t
    simp only [integrand,resolvent,line,sub_zero,Complex.ofReal_one,Complex.ofReal_zero,
      zero_smul,one_smul,add_zero,inv_one,Matrix.mul_one,Matrix.one_mul,Matrix.sub_mul,
      Matrix.mul_sub]
    abel
  apply smul_right_injective (Matrix μ κ ℂ) (show (t:ℂ) ≠ 0 by exact_mod_cast e)
  dsimp only
  rw [variation p q A h,smul_sub,←Matrix.smul_mul,←Matrix.mul_smul,
    primitive p h,primitive q h,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  abel

lemma chain (p : X.PosDef) (q : Z.PosDef) (A : Matrix μ κ ℂ) :
    K X Z (X*A-A*Z) = lg X * A - A * lg Z := by
  have i : IntervalIntegrable (fun t => integrand X (1:Op μ) (X-1) t * A) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuousOn_iff_continuous_restrict.mp (cont p PosDef.one (X-1))).matrix_mul
        (continuous_const (y:=A)))
  have j : IntervalIntegrable (fun t => A * integrand Z (1:Op κ) (Z-1) t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuous_const (y:=A)).matrix_mul
        (continuousOn_iff_continuous_restrict.mp (cont q PosDef.one (Z-1))))
  unfold lg K
  rw [finish (finite p PosDef.one _),start (finite q PosDef.one _),
    ←intervalIntegral.integral_sub i j]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  exact fun _ h => divided p q A h

lemma difference (p : X.PosDef) (q : Y.PosDef) : K X Y (X-Y) = lg X-lg Y := by
  simpa only [mul_one,one_mul] using chain p q (1:Op μ)

end Gibbs.Loewner
