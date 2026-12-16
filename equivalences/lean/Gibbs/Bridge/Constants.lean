import Gibbs.Transit.Uniform

/-! # The exact entropy contraction rate obtained from four comparisons -/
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

def rate (θ K J a b C : ℝ) := (1-θ)/(C + (b+a*(θ+K))*J)

lemma positive (u : 0 ≤ θ) (v : θ < 1) (g : 0 ≤ K) (j : 0 ≤ J)
    (f : 0 ≤ a) (h : 0 ≤ b) (c : 0 < C) :
    0 < rate θ K J a b C := by
  exact div_pos (sub_pos.mpr v) (by positivity)

theorem combine (u : 0 ≤ θ) (v : 0 ≤ K) (j : 0 ≤ J)
    (f : 0 ≤ a) (h : 0 ≤ b) (w : 0 < C)
    (x : X₀ - F₀ ≤ a*E₀) (y : F₁ - X₁ ≤ a*E₁)
    (g : E₁ ≤ K*E₀) (m : X₁ ≤ θ*X₀ + b*E₀)
    (p : F₀ - F₁ ≤ C*I₀) (q : E₀ ≤ J*I₀) :
    rate θ K J a b C * F₀ ≤ I₀ := by
  rw [rate,div_mul_eq_mul_div]
  have l : 0 ≤ b + a*(θ+K) := by positivity
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left x u,y,mul_le_mul_of_nonneg_left g f,m,p,
    mul_le_mul_of_nonneg_left q l]

def Compares (H : Sample d) (L : H.sites → Op (Block H)) (a b θ : ℝ) :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : State (H.Space × κ)} {σ : State κ}, ρ.Faithful → σ.Faithful → ρ.Marginal σ →
    ∀ {Ξ : ℝ → State (Block H × κ)}, Transit.Run H ρ Ξ →
    ∃ X₀ X₁ : ℝ,
      X₀ - ρ.entropy (H.target.prod σ) ≤ a * Grow.energy L (Lift.initial ρ) ∧
      (Lift.physical (Ξ 1)).entropy (H.target.prod σ) - X₁ ≤ a * Grow.energy L (Ξ 1) ∧
      X₁ ≤ θ*X₀ + b*Grow.energy L (Lift.initial ρ)


end Gibbs.Bridge
