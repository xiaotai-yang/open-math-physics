import Gibbs.Transit.Rates

/-! # Interior and endpoints of the entropy comparison -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transit
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError TraceDual MovingMetric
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
  {χ : Site d → ℝ}
  {B₁ B₂ : Op (Block H)}
variable {J₀ : Op (Block H × κ)} {j : Axis}
variable {Ξ : ℝ → State (Block H × κ)} {l : Data S}

abbrev Run (H : Sample d) (ρ : State (H.Space × κ)) (Ξ : ℝ → State (Block H × κ)) :=
  Decay.Run (amplify (Synthesis.sampler H) κ) (Lift.initial ρ) Ξ

lemma positive [Nonempty κ] (j : ρ.Faithful) (y : Run H ρ Ξ) (b : 0 ≤ t) :
    (Lift.physical (Ξ t)).Faithful :=
  faithful ((CommonFlow.sampler H.energy (onsite H.sites)).positive b)
    ((Synthesis.doubled H).reproduces (y.map t b)) j

lemma difference [Nonempty κ] (j : ρ.Faithful) (o : σ.Faithful) (y : Run H ρ Ξ) (b : 0 ≤ t) :
    entropy H σ (path H (Lift.initial ρ).mat t) ≤ entropy H σ (path H (Lift.initial ρ).mat 0) := by
  have w : path H (Lift.initial ρ).mat t = (Ξ t).mat := TraceDual.run y b
  rw [w,actual (positive j y b) o,original j o]
  exact decrease (CommonFlow.sampler H.energy (onsite H.sites))
    (Decay.station_mem H.stationary σ) b ((Synthesis.doubled H).reproduces (y.map t b))
    j (H.target.prod_faithful σ H.faithful o)

lemma close [Nonempty κ] (S : Setup F p q) (c : Expense.Controls H L S.L S.A S.c)
    (j : ρ.Faithful) (y : Run H ρ Ξ) (b : 0 ≤ t) :
    0 ≤ DriftMetric.extra S.bins H (path H (Lift.initial ρ).mat t) ∧
    0 ≤ value S.bins H (path H (Lift.initial ρ).mat t) ∧
    0 ≤ meter H L (path H (Lift.initial ρ).mat t) := by
  have w : path H (Lift.initial ρ).mat t = (Ξ t).mat := TraceDual.run y b
  have a := positive j y b
  rw [w,measured]
  exact ⟨(DriftMetric.extra_range _ a).1,MovingMetric.nonneg _ _ a,DriftMetric.energy_nn c _⟩


end Gibbs.Transit
