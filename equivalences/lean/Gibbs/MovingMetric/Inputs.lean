import Gibbs.Deposit.Remove

/-! # Construct the moving correction as a linear function of the doubled state -/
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

abbrev cell (B : Binning.Bins r δ) (H : Sample d) (i : H.sites) (j : Axis) (u : ℝ) :=
  atSeed (FinitePatch.last B u) H i j

def push (H : Sample d) (A : Op (Block H)) :=
  ∑ j, Lift.bracket (Synthesis.driftOp H.energy (onsite H.sites j))ᴴ A

def squares (B : Binning.Bins r δ) (H : Sample d) (κ : Type)
    [Fintype κ] [DecidableEq κ] (f : Op (Block H) → Op (Block H)) (i : H.sites) :=
  ∑ j : Axis, ∑ u ∈ B.points, block κ (f (cell B H i j u)) (f (cell B H i j u))

def correction (B : Binning.Bins r δ) (H : Sample d) (κ : Type)
    [Fintype κ] [DecidableEq κ] (i : H.sites) :=
  Deposit.atSite H κ i + squares B H κ id i + squares B H κ (push H) i

abbrev pad (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) (i : H.sites) :=
  correction B H κ i M

lemma squares_nn (B : Binning.Bins r δ) (R : State (Block H × κ)) (f : Op (Block H) → Op (Block H))
    (i : H.sites) : 0 ≤ squares B H κ f i R.mat := by
  simp only [squares,ContinuousLinearMap.sum_apply]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => TraceDual.positive R _

end Gibbs.MovingMetric
