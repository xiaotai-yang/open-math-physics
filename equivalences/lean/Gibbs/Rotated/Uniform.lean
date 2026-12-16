import Gibbs.Rotated.AllRanks

/-! # Uniform constants for the decrease of entropy in the exchange coordinates -/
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
open Set Filter
open scoped Topology
variable {cost₀ : ℝ} {t₁ : Transit.Data S}

def Drop (S : Setup F p q) (b r θ B : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ {W : Op (Block H)} (w : W ∈ unitary _),
    Scatter.Local H w p q b → Turn.Preserves H w (Turn.level d) r →
    ∀ {L : H.sites → Op (Block H)}, Expense.Controls H L S.L S.A S.c →
    ∀ {I : Finset H.sites}, Scatter.Idle H I →
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : State (Block H × κ)}
      {Ξ : ℝ → State (Block H × κ)} {σ : State κ}, Run H Ω Ξ →
      (∀ t ∈ Icc (0:ℝ) 1, (Lift.physical (Ξ t)).Marginal σ) →
      (∀ t ∈ Icc (0:ℝ) 1, Scatter.Exposed H I (Lift.physical (Turn.rotate w (Ξ t))) σ) →
        Turn.value H σ (Turn.rotate w (Ξ 1)) ≤ θ * Turn.value H σ (Turn.rotate w Ω) +
          B * Grow.energy L Ω

theorem uniform (l : Transit.Data S) (h : Qualitative F) (v : Regular F)
    (s : step d ≤ q) (y : 0 ≤ b) (z : 0 ≤ r) :
    ∃ θ B, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ Drop S b r θ B := by
  obtain ⟨a,c,i,j,t⟩ := Scatter.uniform S h v s y
  obtain ⟨K,e,g⟩ := energy l z
  refine ⟨theta a,error a c K,theta_pos _,theta_lt i,error_nn i j e,?_⟩
  intro H k W w l m L u I h₀ κ _ _ Ω Ξ σ h m₀ x
  exact all_ranks t g i j k w l m u h₀ h m₀ x


end Gibbs.Rotated
