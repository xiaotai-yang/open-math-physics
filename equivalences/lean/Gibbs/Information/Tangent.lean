import Gibbs.Information.Trace

/-! # The upper divergence estimate directly from the logarithm tangent -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Information
open Alignment CkgGap Double Loewner Shift Skew
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {L P : Energy μ} {R : Energy κ} {Q : Energy ι}
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}

theorem divergence_le (p : D.PosDef) (q : S.PosDef) :
    divergence D S ≤ metric S S (D-S) := by
  rw [divergence,←radial q (D-S),metric,Skew.symm (D-S),Skew.sub _ D S,Skew.symm _ D,
    Skew.symm _ S]
  exact sub_le_sub_right (mono_pair p.posSemidef.nonneg (Loewner.upper p q)) _

lemma excess (p : D.PosDef) (h : 0 ≤ G) :
    pair D (lg (D+G)-lg D) ≤ Envelope.mass G := by
  have a := divergence_nonneg p (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp h))
  rw [divergence,Skew.sub,Envelope.sub,Envelope.add] at a
  rw [Skew.sub]
  linarith

lemma bound (p : D.PosDef) (h : 0 ≤ G) :
    divergence D (D+G) ≤ Envelope.mass G := by
  have a := positive_pair p.posSemidef.nonneg (sub_nonneg.mpr
    (logarithm_mono (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp h)) p
      (le_add_of_nonneg_right h)))
  rw [Skew.sub] at a
  rw [divergence,Skew.sub,Envelope.sub,Envelope.add]
  linarith

end Gibbs.Information
