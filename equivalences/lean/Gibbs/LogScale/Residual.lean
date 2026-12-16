import Gibbs.LogScale.Switch

/-! # A logarithmic distance loss in the reverse comparison -/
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

theorem residual (l : (Y*Yᴴ).PosDef) (g : 0 ≤ G) (v : 0 ≤ M) (j : 0 ≤ H)
    (n : (Yᴴ*Y+M).PosDef) (A : Op μ) (B : Op κ)
    (e : Z = A*Y-Y*B) (m : Z*Zᴴ ≤ (a:ℂ) • (Y*Yᴴ+G)) (k : 1 ≤ a) :
    2 * matHsNorm (act (root (Y*Yᴴ+G) (Yᴴ*Y+M)) Z)^2 ≤
      metric (Y*Yᴴ+H) (Y*Yᴴ) (Z*Yᴴ) + (3+log a)*matHsNorm Z^2 +
      ((‖A‖+‖B‖)*(√(Envelope.mass G)+√(Envelope.mass M)))^2 + Envelope.mass H := by
  have p := l.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have h : Y*Yᴴ ≤ Y*Yᴴ+H := le_add_of_nonneg_right j
  have f := Trial.enlarge l h
  have y := (ChangeLevel.order l (posSemidef_conjTranspose_mul_self Y) h Z).trans (band f l Z).1
  have t := cost p f j (add_le_add_left (le_add_of_nonneg_right g) _) Z m k
  let b := (‖A‖+‖B‖)*(√(Envelope.mass G)+√(Envelope.mass M))
  have u : matHsNorm (ChangeLevel.defect (Y*Yᴴ+G) (Yᴴ*Y+M) (Y*Yᴴ) (Yᴴ*Y) Z) ≤ b := by
    rw [e]
    exact Shift.changing l g v n A B
  have w := (le_abs_self _).trans ((Skew.cauchy _ _).trans
    (mul_le_mul_of_nonneg_left u (matHsNorm_nonneg Z)))
  rw [ChangeLevel.identity p n.posSemidef (Y*Yᴴ+H) (Y*Yᴴ) (Yᴴ*Y) Z]
  dsimp [b] at *
  linarith only [w,t,y,sq_nonneg (matHsNorm Z - (‖A‖+‖B‖)*(√(Envelope.mass G)+√(Envelope.mass M)))]

end Gibbs.LogScale
