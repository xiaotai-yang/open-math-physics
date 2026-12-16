import Gibbs.LogScale.Scalar

/-! # Charge a loose domination factor only through its logarithm -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LogScale
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

theorem swap (p : D.PosDef) (q : A.PosDef) (g : 0 ≤ G)
    (h : A ≤ (a:ℂ) • D + G) (z : 0 ≤ X) (m : X ≤ (a:ℂ) • D) (k : 0 < a) :
    pair X (lg A-lg D) ≤ Envelope.mass G + log a * Envelope.mass X := by
  have e := ChangeLevel.swap (posDef_smul_real p k) q g h z (a:=1)
    (by simpa only [Complex.ofReal_one,one_smul] using m) zero_le_one
  rw [one_mul] at e
  have u : pair X (lg ((a:ℂ) • D)-lg D) = log a * Envelope.mass X := by
    rw [scaled p k,Skew.symm,ChangeLevel.scale,pair,conjTranspose_one,Matrix.one_mul]
    rfl
  rw [←u,Skew.sub,Skew.sub]
  rw [Skew.sub] at e
  linarith only [e]

omit [DecidableEq κ] in
lemma cost (p : D.PosDef) (q : A.PosDef) (g : 0 ≤ G)
    (h : A ≤ D+G) (Z : Matrix μ κ ℂ) (m : Z*Zᴴ ≤ (a:ℂ) • D) (k : 1 ≤ a) :
    pair (Z*Zᴴ) (lg A-lg D) ≤ Envelope.mass G + log a * matHsNorm Z^2 := by
  have s : D ≤ (a:ℂ) • D := by
    simpa only [Complex.ofReal_one,one_smul] using Envelope.increase k p.posSemidef.nonneg
  rw [←Envelope.square]
  exact swap p q g (h.trans (add_le_add_left s _))
    (posSemidef_self_mul_conjTranspose _).nonneg m (lt_of_lt_of_le zero_lt_one k)

end Gibbs.LogScale
