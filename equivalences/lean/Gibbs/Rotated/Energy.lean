import Gibbs.Rotated.Integrate

/-! # One uniform bound on the failure count all along a rotated path -/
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

def EnergyBound (S : Setup F p q) (r K : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ {W : Op (Block H)} (w : W ∈ unitary _),
    Turn.Preserves H w (Turn.level d) r →
    ∀ {L : H.sites → Op (Block H)}, Expense.Controls H L S.L S.A S.c →
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : State (Block H × κ)}
        {Ξ : ℝ → State (Block H × κ)}, Run H Ω Ξ →
          ∀ t ∈ Icc (0:ℝ) 1, Grow.energy L (Turn.rotate w (Ξ t)) ≤ K * Grow.energy L Ω

theorem energy (l : Transit.Data S) (v : 0 ≤ r) :
    ∃ K ≥ 0, EnergyBound S r K := by
  obtain ⟨s,z,g⟩ := Grow.localized d (Turn.level d) S.positive S.decay
  obtain ⟨u,y,m⟩ := Contract.constant d (Turn.level d) S.positive S.decay
  have p := Turn.price_nn d (mul_nonneg z.le v) y.le
  refine ⟨Turn.price d (s*r) u * Real.exp l.K,mul_nonneg p (Real.exp_pos _).le,?_⟩
  intro H k W w t L c κ _ _ Ω Ξ h a j
  letI : Nonempty κ := Ω.has_index.map Prod.snd
  obtain ⟨U,T,f,b⟩ := c.prepared
  refine (Turn.evolution t c m z.le y.le (fun i ↦ g f (x:=i) (b i)) (Ξ a)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p
  have x : Grow.energy L (Ξ a) ≤ Real.exp (l.K*a) * Grow.energy L Ω :=
    Grow.memory (l.grows k f b) h j.1
  exact x.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right l.pos.le j.2)) (DriftMetric.energy_nn c Ω))


end Gibbs.Rotated
