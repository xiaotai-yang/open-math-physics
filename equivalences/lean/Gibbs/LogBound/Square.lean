import Gibbs.Levels.Log
import Gibbs.Quantum.Numerical

/-! # A two-term order estimate from a single square -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


lemma completed (X : Op μ) (b : ℝ) (u : Aᴴ = -A) :
    let V := (b:ℂ) • (1:Op μ) + A
    V * X * Vᴴ + (((b^2:ℝ):ℂ) • X - A*X*Aᴴ) =
      (b:ℂ) • ((((2*b:ℝ):ℂ) • X) - (X*A-A*X)) := by
  dsimp only
  rw [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    conjTranspose_one,u,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_neg,Matrix.mul_neg,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  module

lemma order (p : X.PosDef) (w : 0 < b) (u : Aᴴ = -A)
    (h : A * X * Aᴴ ≤ ((b^2:ℝ):ℂ) • X) :
    X*A-A*X ≤ ((2*b:ℝ):ℂ) • X := by
  have e := (p.posSemidef.mul_mul_conjTranspose_same ((b:ℂ) • (1:Op μ) + A)).add
    (Matrix.le_iff.mp h)
  rw [completed X b u] at e
  have k := CkgGap.posSemidef_smul_nonneg e (inv_pos.mpr w).le
  rw [smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ w.ne',Complex.ofReal_one,one_smul] at k
  exact Matrix.le_iff.mpr k

end Gibbs.LogBound
