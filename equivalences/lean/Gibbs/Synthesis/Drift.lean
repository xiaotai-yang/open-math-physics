import Gibbs.Synthesis.Generator

/-! # The exact drift and its mirror on the right -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

lemma balance (D : Energy μ) (P : Op μ) :
    (D.modes P).loss * D.root = D.root * (D.modes P).lossᴴ := by
  apply D.toBasis_injective
  rw [Energy.toBasis_mul,Energy.toBasis_mul,Energy.toBasis_star,modes_loss,
    Energy.root,Energy.to_from,drift_balance]

lemma mirror (D : Energy μ) (P : Op μ) :
    D.slide (1/2) (D.modes P).loss = (D.modes P).lossᴴ := by
  rw [Energy.slide,Energy.power_root,Matrix.mul_assoc,balance,←Matrix.mul_assoc,
    ←Energy.power_root,Energy.power_mul,add_neg_cancel,Energy.power_zero,Matrix.one_mul]

def toRow (μ : Type) [Fintype μ] [DecidableEq μ] :=
  (leftOp μ μ).toAlgHom.toLinearMap

def toCol (D : Energy μ) := toRow μ - residualMap D

lemma toRow_apply (A : Op μ) : toRow μ A = Lift.row A := rfl

lemma toCol_apply (D : Energy μ) (A : Op μ) : toCol D A = Lift.col D A := by
  rw [toCol,LinearMap.sub_apply,toRow_apply,Lift.split,sub_sub_cancel]

lemma Frame.cross (b : Frame D) (P : Op μ) :
    Integrable (fun u => Lift.cross D (Rows.jump D P u)) ∧
    (∫ u, Lift.cross D (Rows.jump D P u)) =
      ∑ k, Lift.cross D (b.list P k) := by
  have h := b.polar P (toRow μ) (toCol D) 1
  simp only [Matrix.mul_one,toRow_apply,toCol_apply,Lift.star] at h
  exact h

end Gibbs.Synthesis
