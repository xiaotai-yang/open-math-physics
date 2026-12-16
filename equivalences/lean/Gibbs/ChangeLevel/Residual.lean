import Gibbs.ChangeLevel.Reverse
import Gibbs.Shift.Theorem

/-! # A transported cell row tested at an unrelated logarithmic center -/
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

theorem residual (l : (Y*Yᴴ).PosDef) (g : 0 ≤ G) (v : 0 ≤ M) (b : 0 ≤ H)
    (n : (Yᴴ*Y+M).PosDef) (A : Op μ) (B : Op κ)
    (e : Z = A*Y-Y*B) (m : Z*Zᴴ ≤ (a:ℂ) • (Y*Yᴴ+G)) (k : 0 ≤ a) :
    2 * matHsNorm (act (root (Y*Yᴴ+G) (Yᴴ*Y+M)) Z)^2 ≤
      metric (Y*Yᴴ+H) (Y*Yᴴ) (Z*Yᴴ) + 3 * matHsNorm Z^2 +
      ((‖A‖+‖B‖)*(√(Envelope.mass G)+√(Envelope.mass M)))^2 + a * Envelope.mass H := by
  have p := l.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  refine reverse p n.posSemidef l (le_add_of_nonneg_right b) b
    (add_le_add_left (le_add_of_nonneg_right g) _) m k ?_
  rw [e]
  exact Shift.changing l g v n A B

theorem at_source (l : (Y*Yᴴ).PosDef) (g : 0 ≤ G) (v : 0 ≤ M) (b : 0 ≤ H)
    (m : Z*Zᴴ ≤ Y*Yᴴ+H) :
    metric (Y*Yᴴ+H) (Y*Yᴴ) (Z*Yᴴ) ≤
      2 * matHsNorm (act (root (Y*Yᴴ+G) (Yᴴ*Y+M)) Z)^2 + Envelope.mass G := by
  have p := l.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have q := l.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp b)
  simpa only [one_mul] using upper q p l g
    (add_le_add_left (le_add_of_nonneg_right b) _) (Z:=Z)
    (by simpa only [Complex.ofReal_one,one_smul] using m) zero_le_one
    (le_add_of_nonneg_right v)


end Gibbs.ChangeLevel
