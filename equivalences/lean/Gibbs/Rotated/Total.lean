import Gibbs.Rotated.Seed

/-! # The total signed rate is minus the derivative along the conjugated evolution -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Rotated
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

variable {e : H.sites × Axis} {W : Op (Block H)} {w : W ∈ unitary _}
  {V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)} {M₁ : H.sites → Op μ}
  {M₂ : H.sites → Op κ} {α β γ : ℝ} {b₀ : Site d → ℝ}
  {Z₀ : H.sites → ℝ} {A₀ : Op (μ × κ)}
variable {w₁ : Weighted.Constants S} {v₀ : H.sites × Axis → ℝ}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}
open Rotation Triple
variable {Z₀ : Op μ} {K₀ : Generator (Block H)} {P₀ : Op (H.Space × κ)}
  {Ξ : ℝ → State (Block H × κ)} {I : Finset H.sites}
  {Ω₀ : State (Block H × κ)} {T₀ : State κ}

lemma test_sum (w : W ∈ unitary _) (X : Op (H.Space × κ)) :
    Turn.watch (move w (Synthesis.sampler H)) κ X =
      ∑ j, Turn.watch (move w (atSeed H j)) κ X := by
  simp only [Turn.watch_at,amplified,at_test,Synthesis.sampler,amplify_sum,
    ContinuousLinearMap.sum_apply,map_sum]

theorem total (w : W ∈ unitary _) (o : σ.Faithful)
    (j : (Lift.physical R).Faithful) (v : Lift.Amplitude R P) :
    -Turn.speed H (move w (Synthesis.sampler H)) σ R =
      Scatter.output H (Scatter.rowMap H κ) (Scatter.rowMap H ν) (Triple.turn w) P := by
  have n := move_one w (Synthesis.doubled H).unit
  have l : (P * Pᴴ).PosDef := v.physical ▸ Flux.faithful j
  rw [Turn.rate n o j v,← neg_mul,test_sum,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => seed w l i)


end Gibbs.Rotated
