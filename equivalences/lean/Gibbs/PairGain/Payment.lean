import Gibbs.PairGain.Site

/-! # The global dissipation of the corrections pays for the entire extra logarithm -/
noncomputable section
open Real Finset MeasureTheory Filter
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Topology
namespace Gibbs.PairGain
open Alignment CkgGap Double Loewner Shift Skew Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {A B C D F G H X S U V J : Op μ} {N M T : Op κ}
  {Y Z W : Matrix μ κ ℂ} {s t a b c x y r : ℝ}
  {f g h : ℝ → Op μ}
open Production KernelFlow TraceDual
variable {L T₀ : Generator μ}
open CommonFlow Synthesis
variable {V₀ : ι → Op μ} {B₀ : ι → Op κ}
  {D₀ : Energy μ} {P : Op μ} {ρ : State μ}
variable {R M₀ : Op μ} {T₁ : ι → Matrix μ κ ℂ}
open CompactChange
variable {d : ℕ} {H₀ : Sample d}
  {η : State (Block H₀ × κ)} {Y₀ : Matrix (H₀.Space × κ) (H₀.Space × ν) ℂ}
  {X₀ : Op (H₀.Space × κ)} {P₀ : Op H₀.Space} {i : H₀.sites}

def payment {r δ : ℝ} (B : Binning.Bins r δ) (H : Sample d)
    (M : Op (Block H × κ)) :=
  let S := block κ 1 1 M
  ∑ i, dissipation (amplify H.sampler κ) S (MovingMetric.pad B H M i)

theorem paid [Nonempty κ] {δ : ℝ} (B : Binning.Bins r δ) (f : (Lift.physical η).Faithful) :
    MovingMetric.debt B H₀ η ≤ 2 * payment B H₀ η.mat +
      36 * MovingMetric.volume B H₀ η.mat := by
  obtain ⟨Y,z⟩ := Lift.purify η
  have m := sum_le_sum (s:=univ) fun i _ => local_le z f i (MovingMetric.jumps B η i)
  rw [sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at m
  simpa only [MovingMetric.debt,payment,TraceDual.state,MovingMetric.volume] using m

end Gibbs.PairGain
