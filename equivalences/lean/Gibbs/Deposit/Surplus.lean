import Gibbs.Deposit.Site

/-! # Change the logarithm once for all jumps centered at a site -/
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

theorem change (h : Lift.Amplitude η Y₀) (p : (Y₀*Y₀ᴴ).PosDef)
    (a : ∀ i, 0 ≤ D₀ i) (b : ∀ i, atSite H₀ κ i η.mat ≤ R i) :
    Weighted.totalExtra H₀ (leftOp H₀.Space κ) (leftOp H₀.Space ν) Y₀ D₀ ≤
      (∑ i, term H₀ η (Y₀*Y₀ᴴ) R i) + ∑ i, Envelope.mass (D₀ i) := by
  rw [sum h,←Finset.sum_add_distrib]
  exact sum_le_sum fun i _ => ChangeLevel.surplus p (a i)
    ((site_nn η i).trans (b i)) (site_nn η i) (b i)

lemma cost_nonneg (h : Lift.Amplitude η Y₀) (p : (Y₀*Y₀ᴴ).PosDef)
    (b : ∀ i, atSite H₀ κ i η.mat ≤ R i) (i : H₀.sites) :
    0 ≤ term H₀ η (Lift.physical η).mat R i := by
  have l := (site_nn η i).trans (b i)
  rw [h.physical]
  exact positive_pair (site_nn η i) (sub_nonneg.mpr (logarithm_mono
    (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp l)) p (le_add_of_nonneg_right l)))

end Gibbs.Deposit
