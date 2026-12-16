import Gibbs.ChangeLevel.Residual

/-! # The same change of reference covers all jumps at a site -/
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

theorem surplus (p : S.PosDef) (g : 0 ≤ G) (h : 0 ≤ H)
    (x : 0 ≤ X) (m : X ≤ H) :
    pair X (lg (S+G)-lg S) ≤ pair X (lg (S+H)-lg S) + Envelope.mass G := by
  have l := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp g)
  have q := p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)
  have v : X ≤ (((1:ℝ):ℂ)) • (S+H) := by
    rw [Complex.ofReal_one,one_smul]
    exact m.trans (le_add_of_nonneg_left p.posSemidef.nonneg)
  have y := swap q l g (add_le_add_left (le_add_of_nonneg_right h) _) x v zero_le_one
  rw [Skew.sub,one_mul] at y
  rw [Skew.sub,Skew.sub]
  linarith


end Gibbs.ChangeLevel
