import Gibbs.Rotated.Endpoints

/-! # Product entropy decay including arbitrary kernels of the memory and rows -/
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

theorem all_ranks (u : Scatter.Estimate S b a c) (v : EnergyBound S r K)
    (a₀ : 0 < a) (c₀ : 0 ≤ c) (k : H ∈ F) (w : W ∈ unitary _)
    (l : Scatter.Local H w p q b) (m : Turn.Preserves H w (Turn.level d) r)
    (h : Expense.Controls H L S.L S.A S.c) (y : Scatter.Idle H I)
    (g : Run H Ω₀ Ξ)
    (n : ∀ t ∈ Icc (0:ℝ) 1, (Lift.physical (Ξ t)).Marginal σ)
    (x : ∀ t ∈ Icc (0:ℝ) 1, Scatter.Exposed H I (Lift.physical (Turn.rotate w (Ξ t))) σ) :
    Turn.value H σ (Turn.rotate w (Ξ 1)) ≤ theta a * Turn.value H σ (Turn.rotate w Ω₀) +
      error a c K * Grow.energy L Ω₀ := by
  obtain ⟨T,f⟩ := Decay.standard σ
  have q := endpoint m f g zero_le_one (n 1 ⟨zero_le_one,le_rfl⟩)
  have i := endpoint m f g le_rfl (n 0 ⟨le_rfl,zero_le_one⟩)
  rw [g.start] at i
  apply le_of_tendsto_of_tendsto q ((i.const_mul (theta a)).add (errors T h (error a c K) Ω₀))
  filter_upwards [Decay.small_pos] with δ p
  have z : δ ∈ Icc (0:ℝ) 1 := ⟨p.1.le,p.2⟩
  exact faithful u v a₀ c₀ k w l m h y (regular_run g T z) (Decay.mix_faithful f σ p)
    (fun _ _ => positive m f p _) (fun t a => exposed m T z (x t a))


end Gibbs.Rotated
