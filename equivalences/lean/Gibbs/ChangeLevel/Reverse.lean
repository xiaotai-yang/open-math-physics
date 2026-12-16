import Gibbs.ChangeLevel.Decompose

/-! # From the transported metric to a weight with any other center -/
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

theorem reverse (p : D.PosDef) (q : N.PosSemidef) (l : (Y*Yᴴ).PosDef)
    (v : Y*Yᴴ ≤ A) (g : 0 ≤ G) (h : A ≤ D+G)
    (m : Z*Zᴴ ≤ (a:ℂ) • D) (k : 0 ≤ a)
    (b₀ : matHsNorm (defect D N (Y*Yᴴ) (Yᴴ*Y) Z) ≤ b) :
    2 * matHsNorm (act (root D N) Z)^2 ≤
      metric A (Y*Yᴴ) (Z*Yᴴ) + 3 * matHsNorm Z^2 + b^2 + a * Envelope.mass G := by
  have f := Trial.enlarge l v
  have y := (order l (posSemidef_conjTranspose_mul_self Y) v Z).trans (band f l Z).1
  have t := swap p f g h (posSemidef_self_mul_conjTranspose Z).nonneg m k
  have z := Skew.cauchy Z (defect D N (Y*Yᴴ) (Yᴴ*Y) Z)
  have w := (le_abs_self _).trans (z.trans (mul_le_mul_of_nonneg_left b₀ (matHsNorm_nonneg Z)))
  rw [identity p q A (Y*Yᴴ) (Yᴴ*Y) Z]
  linarith only [w,t,y,sq_nonneg (matHsNorm Z-b)]


end Gibbs.ChangeLevel
