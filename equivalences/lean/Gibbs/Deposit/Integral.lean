import Gibbs.TraceDual.Testing

/-! # Express the continuous gain in any representation by a finite sum -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Deposit
open Alignment CkgGap Double Shift Skew Loewner Information
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {A B C D G H X S U : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
variable {L : Op κ →L[ℂ] Op μ} {f : Op κ →⋆ₐ[ℂ] Op μ}
variable {ν : Type} [Fintype ν] [DecidableEq ν]
  {ρ : State ((μ × μ) × κ)} {P : Matrix (μ × κ) (μ × ν) ℂ}
variable {d : ℕ} {H₀ : Sample d} {i : H₀.sites} {F : Energy μ} {O : Op μ}

lemma integral (F : Energy ι) (A : Op ι) (f : Op (ι × ι) →⋆ₐ[ℂ] Op μ) (X : Op μ) :
    (∫ u, (Flux.jump F A f u)ᴴ * X * Flux.jump F A f u) =
    ∑ k, (f (Flux.finitePart F A k))ᴴ * X * f (Flux.finitePart F A k) := by
  let g := f.toLinearMap.comp (Binning.residualMap F)
  simp only [Flux.jump,Binning.row_map]
  exact ((Synthesis.frame F).polar A g g X).2

lemma evaluate (Y : Matrix μ κ ℂ) (X : Op μ) (J : Op (μ × κ)) :
    Flux.sample (vec Y) (vec Y) (Jᴴ*leftOp μ κ X*J) = pair (Start.square Y J) X := by
  rw [Flux.test_gain,←vec_act,←vec_act,Information.vec_pair,Shift.act_left]
  rw [Start.square,ChangeLevel.charged]

end Gibbs.Deposit
