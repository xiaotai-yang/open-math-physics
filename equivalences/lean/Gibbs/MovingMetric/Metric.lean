import Gibbs.MovingMetric.Cover

/-! # The moving metric and its equality with the purification formula -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingMetric
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted TraceDual
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
variable {P : Matrix (H.Space × κ) (H.Space × ν) ℂ} {ρ : State (H.Space × κ)}
  {σ : State κ} {R : State (Block H × κ)} {L : H.sites → Op (Block H)}
  {D : H.sites → Op (H.Space × κ)} {T : H.sites → Op (H.Space × ν)}
  {B : Binning.Bins r δ} {M₀ : Op (Block H × κ)}

def value (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) :=
  let D := TraceDual.block κ 1 1 M
  ∑ j : H.sites × Axis, ∑ u ∈ B.points,
    Information.metric (D+pad B H M j.1) D (TraceDual.block κ (cell B H j.1 j.2 u) 1 M)

def volume (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) :=
  ∑ i, Envelope.mass (pad B H M i)

def debt (B : Binning.Bins r δ) (H : Sample d) (R : State (Block H × κ)) :=
  ∑ i, Deposit.term H R (Lift.physical R).mat (pad B H R.mat) i

theorem read (B : Binning.Bins r δ) (z : Lift.Amplitude R P) :
    value B H R.mat =
      Start.potential B H (leftOp H.Space κ) (leftOp H.Space ν) P (pad B H R.mat) := by
  simp only [value,TraceDual.state,z.physical]
  simp only [TraceDual.cross z]
  rfl

lemma nonneg (B : Binning.Bins r δ) (R : State (Block H × κ))
    (j : (Lift.physical R).Faithful) : 0 ≤ value B H R.mat := by
  have p := Flux.faithful j
  simp only [value,TraceDual.state]
  exact sum_nonneg fun a _ => sum_nonneg fun _ _ =>
    Information.nonneg (p.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp
      (positive B R a.1))) p _

lemma volume_nn (B : Binning.Bins r δ) (R : State (Block H × κ)) :
    0 ≤ volume B H R.mat := sum_nonneg fun _ _ => Envelope.nonneg (positive _ _ _)

end Gibbs.MovingMetric
