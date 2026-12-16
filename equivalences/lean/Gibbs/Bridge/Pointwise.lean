import Gibbs.Bridge.Constants

/-! # Only two endpoint comparisons enter the production estimate -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Bridge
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

variable {Ξ : ℝ → State (Block H × κ)} {l : Transit.Data S} {a₀ a₁ F₀ F₁ X₀ X₁ E₀ E₁ I₀ θ : ℝ}

def constant (l : Transit.Data S) (θ a b : ℝ) :=
  rate θ (Real.exp (l.K*1)) (S.L / π) a b (l.coefficient 1)

theorem constant_pos (l : Transit.Data S) (u : 0 ≤ θ) (v : θ < 1)
    (f : 0 ≤ a) (h : 0 ≤ b) : 0 < constant l θ a b :=
  positive u v (Real.exp_pos _).le (div_nonneg S.factor.le Real.pi_pos.le)
    f h (l.coefficient_pos 1)

theorem pointwise [Nonempty κ] (l : Transit.Data S) (k : H ∈ F)
    (c : Expense.Controls H L S.L S.A S.c)
    (j : ρ.Faithful) (o : σ.Faithful) (y : Transit.Run H ρ Ξ)
    (u : 0 ≤ θ) (f : 0 ≤ a) (h : 0 ≤ b)
    (x : X₀ - ρ.entropy (H.target.prod σ) ≤ a * Grow.energy L (Lift.initial ρ))
    (z : (Lift.physical (Ξ 1)).entropy (H.target.prod σ) - X₁ ≤ a * Grow.energy L (Ξ 1))
    (m : X₁ ≤ θ*X₀ + b*Grow.energy L (Lift.initial ρ)) :
    constant l θ a b * ρ.entropy (H.target.prod σ) ≤ Weighted.production H σ ρ := by
  obtain ⟨U,τ,t,h₀⟩ := c.prepared
  have w := Grow.growth l.grows k t h₀ y zero_le_one
  rw [← Grow.initial] at w
  exact combine u (Real.exp_pos _).le (div_nonneg S.factor.le Real.pi_pos.le) f h
    (l.coefficient_pos 1) x z w m (l.loss k c j o y zero_le_one) (Start.failures c j o)


end Gibbs.Bridge
