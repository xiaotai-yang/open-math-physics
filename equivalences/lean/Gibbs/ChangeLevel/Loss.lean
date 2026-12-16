import Gibbs.ChangeLevel.Potential

/-! # A finite loss bound from four local differential inequalities -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.ChangeLevel
open Information Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

open Set
variable {F R Q E : ℝ → ℝ}

theorem loss (l : 0 ≤ c) (h : ContinuousOn (total F R Q E) (Icc 0 s)) (p : 0 ≤ s)
    (w : ∀ t ∈ Ioc 0 s, F t ≤ F 0 ∧ 0 ≤ R t ∧ 0 ≤ Q t ∧ Rates F R Q E c t)
    (r : 0 ≤ R s) (q : 0 ≤ Q s) (e : 0 ≤ E s) (a₀ : R 0 ≤ a * E 0)
    (b₀ : Q 0 ≤ b * (x + E 0)) :
    F 0 - F s ≤ exp (5*c*s) * (b*x + (2*a+b+1)*E 0) := by
  have v : F 0 - F s ≤ total F R Q E s := by unfold total;linarith
  exact v.trans ((estimate l h p w).trans
    (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le))


end Gibbs.ChangeLevel
