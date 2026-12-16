import Gibbs.Flux.Embed

/-! # Represent the frequency integral by a finite sum inside any test -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Flux
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
open Synthesis
variable {F : Energy ι} {P : Op ι}

def finitePart (F : Energy ι) (P : Op ι) (k : ι × ι) :=
  Binning.residualMap F ((frame F).list P k)

lemma finite_sum (F : Energy ι) (P : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ)
    (X : Op μ) :
    change (jump F P f) (f (driftOp F P)) X =
      (∑ k, (f (finitePart F P k))ᴴ * X * f (finitePart F P k)) -
        f (driftOp F P)*X-X*(f (driftOp F P))ᴴ := by
  let g := f.toLinearMap.comp (Binning.residualMap F)
  simp only [change,jump,Binning.row_map]
  exact congrArg (fun V => V - f (driftOp F P)*X - X*(f (driftOp F P))ᴴ)
    ((frame F).polar P g g X).2

lemma additive (F : Energy ι) (P : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ)
    (X Y : Op μ) :
    change (jump F P f) (f (driftOp F P)) (X+Y) =
      change (jump F P f) (f (driftOp F P)) X +
      change (jump F P f) (f (driftOp F P)) Y := by
  simp only [finite_sum,Matrix.add_mul,Matrix.mul_add,Finset.sum_add_distrib]
  abel


end Gibbs.Flux
