import Gibbs.Pulse.Product

/-! # The entropy budget after evaluating the four probabilities -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Pulse
open Alignment CkgGap Double Loewner Shift
variable {μ κ ι ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  {α : Type} [DecidableEq α] {Λ : Finset α}
  {ρ σ : State (Bits Λ × μ)} {η : State μ} {π₀ : State (Bits Λ)} {x : Λ}

open Information Ensemble
variable {Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ}
  {D : Op (Bits Λ × μ)} {N : Op (Bits Λ × κ)}

def diff (x : Λ) (j : Option Axis) (Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ) :=
  displacement (row μ x j) (row κ x j) Y

lemma norm_le (p : D.PosDef) (q : N.PosSemidef) (Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ) :
    matHsNorm Y^2 ≤ matHsNorm (act (root D N) Y)^2 := by
  rw [Information.square p q]
  refine le_add_of_nonneg_right (mul_nonneg (by norm_num) ?_)
  rw [gapLog,act_sub,Skew.sub,act_left,←logarithm_left p,sub_nonneg]
  exact pair_mono (logarithm_mono (sum_pd p q) (LogBound.row_positive p _) (row_le q D)) Y

lemma cost (p : D.PosDef) (q : N.PosSemidef) (Y : Matrix (Bits Λ × μ) (Bits Λ × κ) ℂ)
    (x : Λ) : price D N Y uniform (row μ x) (row κ x) ≤
      3*Envelope.mass (D-Y*Yᴴ) +
      6*∑ j, matHsNorm (act (root D N) (diff x j Y))^2 := by
  change 3 * (Envelope.mass (D-Y*Yᴴ) + ∑ j, matHsNorm (diff x j Y)^2) +
    12*(∑ j, (1/4:ℝ)*matHsNorm (act (root D N) (diff x j Y))^2) ≤ _
  rw [←Finset.mul_sum]
  have a := sum_le_sum (s := univ) (fun j _ => norm_le p q (diff x j Y))
  linarith only [a]

end Gibbs.Pulse
