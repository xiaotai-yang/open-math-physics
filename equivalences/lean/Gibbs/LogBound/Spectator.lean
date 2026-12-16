import Gibbs.LogBound.Commutator

/-! # Adding a positive spectator gives the same bound -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogBound
open Loewner
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {A B X Y D H R : Op μ} {Z : Op κ}
  {x y a b c s t r : ℝ}


local instance : CStarAlgebra (Op μ) where

lemma sandwich (u : A.IsHermitian) (l : ‖A‖ ≤ b) :
    0 ≤ ((b^2:ℝ):ℂ) • (1:Op μ) - A*A := by
  have h : 0 ≤ A*A := by
    have e := posSemidef_conjTranspose_mul_self A
    rw [u.eq] at e
    exact e.nonneg
  have k : ‖A*A‖ ≤ b^2 :=
    (norm_mul_le _ _).trans (by rw [sq];exact mul_self_le_mul_self (norm_nonneg _) l)
  have y := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg b) h).mp k
  rw [Algebra.algebraMap_eq_smul_one] at y
  rw [sub_nonneg,Complex.coe_smul]
  exact y

lemma free (u : A.IsHermitian) (l : ‖A‖ ≤ b) (g : 0 ≤ Y) (t : Commute A Y) :
    A*Y*A ≤ ((b^2:ℝ):ℂ) • Y := by
  have j : Commute (((b^2:ℝ):ℂ) • (1:Op μ) - A*A) Y :=
    ((Commute.one_left Y).smul_left _).sub_left (t.mul_left t)
  have k := j.mul_nonneg (sandwich u l) g
  rw [Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.mul_assoc A A,t.eq,
    ←Matrix.mul_assoc,sub_nonneg] at k
  exact k

lemma spectator (p : X.PosDef) (g : 0 ≤ Y) (w : 0 < b) (u : A.IsHermitian)
    (h : A * X * A ≤ ((b^2:ℝ):ℂ) • X) (l : ‖A‖ ≤ b) (t : Commute A Y) :
    ‖lg (X+Y) * A - A * lg (X+Y)‖ ≤ 2*b := by
  apply commutator (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)) w u
  rw [Matrix.mul_add,Matrix.add_mul,smul_add]
  exact add_le_add h (free u l g t)

end Gibbs.LogBound
