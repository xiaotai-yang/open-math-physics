import Gibbs.Flux.Exact
import Gibbs.Synthesis.Path

/-! # A doubled seed in an arbitrary matrix representation -/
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

def jump (F : Energy ι) (P : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ) (u : ℝ) :=
    f (Binning.row F P u)

lemma finite (F : Energy ι) (P : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ)
    (X : Op μ) : Integrable (fun u => (jump F P f u)ᴴ * X * jump F P f u) := by
  let g := f.toLinearMap.comp (Binning.residualMap F)
  simp only [jump,Binning.row_map]
  exact ((frame F).polar P g g X).1

lemma integrated (F : Energy ι) (P : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ)
    (X : Op (ι × ι)) :
    f (∫ u, (Binning.row F P u)ᴴ * X * Binning.row F P u) =
      ∫ u, (jump F P f u)ᴴ * f X * jump F P f u := by
  let g := f.toLinearMap.toContinuousLinearMap
  refine (g.integral_comp_comm ((frame F).residual P X).1).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change f (_ᴴ * _ * _) = _
  rw [map_mul,map_mul,embed_star]
  rfl

theorem seed [Nonempty ι] (F : Energy ι) (h : P.IsHermitian)
    (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ) :
    Seed (jump F P f) (f (driftOp F P)) := by
  refine ⟨finite F P f,?_⟩
  have m := integrated F P f 1
  simp only [map_one,Matrix.mul_one] at m
  rw [←embed_star,←map_add,Synthesis.gram F h,m]

lemma on_test (F : Energy ι) (P : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ)
    (X : Op (ι × ι)) :
    change (jump F P f) (f (driftOp F P)) (f X) = f (lifted F P X) := by
  rw [change,Synthesis.formula,map_sub,map_sub,map_mul,map_mul,embed_star,integrated]


end Gibbs.Flux
