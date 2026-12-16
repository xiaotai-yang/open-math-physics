import Gibbs.LogBound.Norm

/-! # A norm estimate for a logarithmic commutator without complex continuation -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


theorem skew (p : X.PosDef) (w : 0 < b) (u : Aᴴ = -A)
    (h : A * X * Aᴴ ≤ ((b^2:ℝ):ℂ) • X) :
    ‖lg X * A - A * lg X‖ ≤ 2*b := by
  have l : (-A) * X * (-A)ᴴ ≤ ((b^2:ℝ):ℂ) • X := by
    rw [conjTranspose_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg]
    exact (neg_neg (A * X * Aᴴ)).le.trans h
  have t := above p w (show (-A)ᴴ = -(-A) by rw [conjTranspose_neg,u]) l
  refine norm_control (by positivity) ?_ (above p w u h) (le_trans (le_of_eq ?_) t)
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      u,(Levels.herm p).eq,Matrix.neg_mul,Matrix.mul_neg]
    abel
  · rw [Matrix.mul_neg,Matrix.neg_mul]
    abel

theorem commutator (p : X.PosDef) (w : 0 < b) (u : A.IsHermitian)
    (h : A * X * A ≤ ((b^2:ℝ):ℂ) • X) :
    ‖lg X * A - A * lg X‖ ≤ 2*b := by
  have k : (Complex.I • A)ᴴ = -(Complex.I • A) := by
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul,u.eq]
  have t := skew p w k (by
    rw [k,Matrix.mul_neg,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Complex.I_mul_I,neg_one_smul]
    exact (neg_neg (A*X*A)).le.trans h)
  rwa [Matrix.mul_smul,Matrix.smul_mul,←smul_sub,norm_smul,Complex.norm_I,one_mul] at t

end Gibbs.LogBound

