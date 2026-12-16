import Gibbs.Deposit.Gain

/-! # One matrix for the entire continuum of physical jumps at a site -/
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
open TraceDual
variable {d : ℕ} {H₀ : Sample d} {i : H₀.sites} {F : Energy μ} {O : Op μ}
open CompactChange
variable {η : State (Block H₀ × κ)} {Y₀ : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}
  {R D₀ : H₀.sites → Op (H₀.Space × κ)}

def atSite (H : Sample d) (κ : Type) [Fintype κ] [DecidableEq κ] (i : H.sites) :=
  ∑ j : Axis, gain κ H.energy (onsite H.sites (i,j))

lemma site_nn (η : State (Block H₀ × κ)) (i : H₀.sites) :
    0 ≤ atSite H₀ κ i η.mat := by
  rw [atSite,ContinuousLinearMap.sum_apply]
  exact sum_nonneg fun _ _ => positive _ _ η

def term (H : Sample d) (η : State (Block H × κ))
    (S : Op (H.Space × κ)) (D : H.sites → Op (H.Space × κ)) (i : H.sites) :=
  pair (atSite H κ i η.mat) (lg (S+D i)-lg S)

lemma sum (h : Lift.Amplitude η Y₀) (D₀ : H₀.sites → Op (H₀.Space × κ)) :
    Weighted.totalExtra H₀ (leftOp H₀.Space κ) (leftOp H₀.Space ν) Y₀ D₀ =
      ∑ i, term H₀ η (Y₀*Y₀ᴴ) D₀ i := by
  rw [Weighted.totalExtra,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [term,atSite,ContinuousLinearMap.sum_apply,pairing]
  exact sum_congr rfl fun j _ => received h H₀.energy (onsite H₀.sites (i,j)) _

end Gibbs.Deposit
