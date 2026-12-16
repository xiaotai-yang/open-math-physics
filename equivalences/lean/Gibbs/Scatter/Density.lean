import Gibbs.Scatter.Sum

/-! # Entropy relative to the full Gibbs state after exposing the tracial spins -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Scatter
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
  {M₂ : H.sites → Op κ} {α β γ cost gain shift : ℝ} {b₀ : Site d → ℝ}
  {Z₀ : H.sites → ℝ} {A₀ : Op (μ × κ)}
variable {w₁ : Weighted.Constants S} {v₀ : H.sites × Axis → ℝ}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}
variable {m : ℕ} {prices₀ : Prices H f g V Y X₀ N₀ m s}
open Information
variable {I : Finset H.sites} {ρ₀ : State (H.Space × κ)} {P₁ : Op (H.Space × κ)}
  {P₂ : Op (H.Space × ν)} {j₀ : Option Axis}
variable {f₁ : Op H.Space →⋆ₐ[ℂ] Op (H.Space × κ)}
  {g₁ : Op H.Space →⋆ₐ[ℂ] Op (H.Space × ν)}
  {p₀ : unitVec (vec P)}

theorem density [Nonempty κ] [Nonempty ν]
    (l : ∀ i : H.sites, S.Valid t₀ p₀ (rowMap H κ) (rowMap H ν) i.val ε (D i) (T i))
    (z : Prices H (rowMap H κ) (rowMap H ν) V P D T m s)
    (g₀ : Resolves B H V (index d p q) m b)
    (y : Idle H I) (x : Exposed H I ρ σ) (v : ρ.mat = P*Pᴴ) (u : ρ.mat.PosDef)
    (w : step d ≤ q) :
    ρ.entropy (H.target.prod σ) ≤
      baseCost S * Smear.totalCost w₀ (LocalError.prepared (rowMap H κ) (rowMap H ν) p₀ t₀) +
      multiplier S B b * s := by
  have e (i : H.sites) : ρ.mat ≤ P * Pᴴ + D i := by
    rw [v]
    exact le_add_of_nonneg_right (l i).row.lower
  have h (i : H.sites) : Pᴴ * P ≤ Pᴴ * P + T i :=
    le_add_of_nonneg_right ((l i).col.base.trans (l i).col.lower)
  have a := S.budget t₀ p₀ w (rowMap H κ) (rowMap H ν)
  refine (reset y x v u e h).trans ((Finset.sum_le_sum (s:=univ)
    (fun i _ ↦ site (l i.val) z g₀ y i.property)).trans ?_)
  rw [baseCost,multiplier,mul_assoc (3*mass S),mul_assoc (96*factor S B b^2)]
  exact sum (Z₀:=fun i ↦ S.profile t₀ p₀ (rowMap H κ) (rowMap H ν) i.val) I z
    (mul_nonneg (by norm_num) (mass_nn _)) (by positivity) a


end Gibbs.Scatter
