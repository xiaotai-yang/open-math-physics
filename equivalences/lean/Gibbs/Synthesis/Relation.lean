import Gibbs.Synthesis.Form

/-! # The exact product relation and Gram identity as frequency integrals -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

def comm (X : Op μ) : Op μ →ₗ[ℂ] Op (μ × μ) :=
  { toFun := fun A => Lift.row (Xᴴ * A - A * Xᴴ)
    map_add' := by
      intro A B
      rw [Matrix.mul_add,Matrix.add_mul,Lift.row,Lift.row,Lift.row,map_sub,map_add,map_add,
        map_sub,map_sub]
      abel
    map_smul' := by
      intro z A
      rw [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,←smul_sub,Lift.row,Lift.row,map_smul] }

lemma comm_star (X A : Op μ) :
    (comm X A)ᴴ = Lift.row (Lift.bracket Aᴴ X) := by
  change (Lift.row (Xᴴ * A - A * Xᴴ))ᴴ = _
  rw [Lift.star,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,Lift.bracket]

lemma Frame.commutes (b : Frame D) (P X : Op μ) :
    Integrable (fun u => Lift.row (Lift.bracket (Rows.jump D P u)ᴴ X) * Binning.row D P u) ∧
    (∫ u, Lift.row (Lift.bracket (Rows.jump D P u)ᴴ X) * Binning.row D P u) =
      ∑ k, Lift.row (Lift.bracket (b.list P k)ᴴ X) * residualMap D (b.list P k) := by
  have h := b.polar P (comm X) (residualMap D) 1
  simp only [Matrix.mul_one,comm_star,←Binning.row_map] at h
  exact h

theorem relation [Nonempty μ] (D : Energy μ) (P X : Op μ) :
    driftOp D P * Lift.row X + Lift.row (CKG.single D P X) =
      Lift.row X * driftOp D P +
        ∫ u, Lift.row (Lift.bracket (Rows.jump D P u)ᴴ X) * Binning.row D P u := by
  rw [((frame D).commutes P X).2]
  exact Lift.covariance (implements D P) ((frame D).jumps P) (single_unital _ _) X

end Gibbs.Synthesis
