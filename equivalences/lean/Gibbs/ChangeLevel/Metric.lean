import Gibbs.ChangeLevel.Gap

/-! # A corrected metric with no derivatives of the logarithmic correction -/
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

theorem compare (p : D.PosDef) (v : A.PosDef) (l : (Y*Yᴴ).PosDef)
    (g : 0 ≤ G) (h : A ≤ D+G) (m : Z*Zᴴ ≤ (a:ℂ) • D) (k : 0 ≤ a) :
    metric D (Y*Yᴴ) (Z*Yᴴ) ≤
      metric A (Y*Yᴴ) (Z*Yᴴ) + matHsNorm Z^2 + a * Envelope.mass G := by
  have t := gap p g m k (posSemidef_conjTranspose_mul_self Y)
  have x := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have j := (band x l Z).1.trans (Trial.antitone v l h le_rfl _)
  linarith only [t,j,(band p l Z).2]

theorem upper (p : D.PosDef) (v : A.PosDef) (l : (Y*Yᴴ).PosDef)
    (g : 0 ≤ G) (h : A ≤ D+G) (m : Z*Zᴴ ≤ (a:ℂ) • D) (k : 0 ≤ a)
    (n : Yᴴ*Y ≤ N) :
    metric D (Y*Yᴴ) (Z*Yᴴ) ≤
      2 * matHsNorm (act (root A N) Z)^2 + a * Envelope.mass G := by
  linarith only [compare p v l g h m k,Information.upper v l n Z]

theorem lower (p : D.PosDef) (v : A.PosDef) (l : (Y*Yᴴ).PosDef)
    (g : 0 ≤ G) (h : A ≤ D+G) (m : Z*Zᴴ ≤ (a:ℂ) • D) (k : 0 ≤ a) :
    2 * matHsNorm (act (root D (Yᴴ*Y)) Z)^2 ≤
      metric A (Y*Yᴴ) (Z*Yᴴ) + 3*matHsNorm Z^2 + a * Envelope.mass G := by
  linarith only [compare p v l g h m k,Information.lower p l Z]


end Gibbs.ChangeLevel
