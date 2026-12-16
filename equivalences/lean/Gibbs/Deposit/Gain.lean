import Gibbs.Deposit.Integral
import Gibbs.TraceDual.Readout

/-! # The jump gain on the row algebra is independent of the purification -/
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

def gain (κ : Type) [Fintype κ] [DecidableEq κ] (F : Energy μ) (A : Op μ) :=
  ∑ k, block κ (Flux.finitePart F A k) (Flux.finitePart F A k)

lemma positive (F : Energy μ) (A : Op μ) (ρ : State ((μ × μ) × κ)) :
    0 ≤ gain κ F A ρ.mat := by
  rw [gain,ContinuousLinearMap.sum_apply]
  exact sum_nonneg fun i _ => TraceDual.positive ρ _

omit [DecidableEq μ] in
lemma pairing {α : Type} [Fintype α] (V : α → Op μ) (A : Op μ) :
    pair (∑ j, V j) A = ∑ j, pair (V j) A := by
  simp only [pair,conjTranspose_sum,Finset.sum_mul,trace_sum,Complex.re_sum]

lemma received (h : Lift.Amplitude ρ P) (F : Energy μ) (A : Op μ) (X : Op (μ × κ)) :
    (∫ u, pair (Start.square P (Flux.jump F A (Flux.place μ κ ν) u)) X) =
      pair (gain κ F A ρ.mat) X := by
  simp_rw [←evaluate]
  rw [(Flux.sample (vec P) (vec P)).integral_comp_comm (Flux.finite _ _ _ _),
    integral,map_sum,gain,ContinuousLinearMap.sum_apply,pairing]
  exact sum_congr rfl fun i _ => by rw [TraceDual.square h,evaluate]

end Gibbs.Deposit
