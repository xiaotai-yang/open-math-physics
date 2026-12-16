import Gibbs.Synthesis.Relation

/-! # Properties of the lifted frequency integral at positive temperature -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

variable [Nonempty μ]

theorem gram (D : Energy μ) (p : P.IsHermitian) :
    driftOp D P + (driftOp D P)ᴴ = ∫ u, (Binning.row D P u)ᴴ * Binning.row D P u := by
  have g := ((frame D).residual P 1).2
  simp only [Matrix.mul_one] at g
  rw [g]
  exact Lift.gram (implements D P) ((frame D).jumps P)
    (single_unital D P) (single_stationary D p)

theorem kills (D : Energy μ) (p : P.IsHermitian) :
    driftOp D P * (purification D.gibbs).mat = 0 ∧
      (driftOp D P)ᴴ * (purification D.gibbs).mat = 0 := by
  have u := implements D P
  refine ⟨?_,Lift.killed u ((frame D).jumps P) (single_unital D P) (single_stationary D p)⟩
  have b := u.vacuum (single_unital D P)
  rw [Lift.ket,Matrix.one_mul] at b
  rw [←show _ = (purification D.gibbs).mat from vec_density _,
    ←Matrix.mul_assoc,b,Matrix.zero_mul]

theorem seed (D : Energy μ) (p : P.IsHermitian) :
    Lift.Doubled D (single D P) (lifted D P) :=
  Lift.builds (implements D P) ((frame D).jumps P) (single_unital D P) (single_stationary D p)

theorem all (D : Energy μ) (V : ι → Op μ) (p : ∀ i, (V i).IsHermitian) :
    Lift.Doubled D (generator D V) (∑ i, lifted D (V i)) :=
  Lift.Doubled.sum fun i => seed D (p i)

end Gibbs.Synthesis
