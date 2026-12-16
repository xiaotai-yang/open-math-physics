import Gibbs.Synthesis.Linear

/-! # The exact observable generator and the frequency-integral gain -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

theorem Frame.jumps (b : Frame D) (P : Op μ) :
    Jumps (single D P) (D.modes P).loss (b.list P) := by
  intro X
  rw [single_modes,Modes.action,Rows.gain]
  have j := discrete b.gram (fun i => D.piece i P) (fun i => D.piece i P) X
  rw [show ∑ i, (b.list P i)ᴴ * X * b.list P i = _ from j]
  rfl

theorem Frame.gain (b : Frame D) (P X : Op μ) :
    Integrable (fun u => (Rows.jump D P u)ᴴ * X * Rows.jump D P u) ∧
    (∫ u, (Rows.jump D P u)ᴴ * X * Rows.jump D P u) =
      ∑ k, (b.list P k)ᴴ * X * b.list P k := b.polar P LinearMap.id LinearMap.id X

theorem Frame.residual (b : Frame D) (P : Op μ) (X : Op (μ × μ)) :
    Integrable (fun u => (Binning.row D P u)ᴴ * X * Binning.row D P u) ∧
    (∫ u, (Binning.row D P u)ᴴ * X * Binning.row D P u) =
      ∑ k, (residualMap D (b.list P k))ᴴ * X * residualMap D (b.list P k) := by
  simp only [Binning.row_map]
  exact b.polar P (residualMap D) (residualMap D) X

end Gibbs.Synthesis
