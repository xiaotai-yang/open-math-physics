import Gibbs.Synthesis.Drift

/-! # A drift and gain written entirely in the original exact frequency variables -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

def driftOp (D : Energy μ) (P : Op μ) :=
  Lift.row (D.modes P).lossᴴ + rightOp μ μ (D.modes P).lossᴴᵀ -
    ∫ u, Lift.cross D (Rows.jump D P u)

lemma Frame.drift (b : Frame D) (P : Op μ) :
    driftOp D P = Lift.parent D (D.modes P).loss (b.list P) := by
  rw [driftOp,(b.cross P).2,Lift.parent,Lift.col,mirror]

def lifted (D : Energy μ) (P : Op μ) :=
  Lift.evolution D (driftOp D P) ((frame D).list P)

theorem physical (D : Energy μ) (P X : Op μ) :
    CKG.single D P X = (∫ u, (Rows.jump D P u)ᴴ * X * Rows.jump D P u) -
      (D.modes P).lossᴴ * X - X * (D.modes P).loss := by
  rw [(frame D).jumps P X,((frame D).gain P X).2]

theorem formula (D : Energy μ) (P : Op μ) (X : Op (μ × μ)) :
    lifted D P X = (∫ u, (Binning.row D P u)ᴴ * X * Binning.row D P u) -
      driftOp D P * X - X * (driftOp D P)ᴴ := by
  rw [lifted,Lift.formula,((frame D).residual P X).2]

theorem implements [Nonempty μ] (D : Energy μ) (P : Op μ) :
    Lift.Implements D (CKG.single D P) (driftOp D P) := by
  rw [(frame D).drift]
  exact Lift.represents D ((frame D).jumps P)

end Gibbs.Synthesis
