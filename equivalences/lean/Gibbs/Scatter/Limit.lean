import Gibbs.Scatter.Estimate

/-! # Remove the volume error at fixed size and retain uniform coefficients -/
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
  {M₂ : H.sites → Op κ} {α β γ : ℝ} {b₀ : Site d → ℝ}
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

def cost (w : Weighted.Constants S) (B : Binning.Bins r δ) (b c : ℝ) :=
  baseCost S + multiple S B c * (extra w b * Weighted.coeff S)

lemma cost_nn (w : Weighted.Constants S) (B : Binning.Bins r δ) (c : ℝ) (v : 0 ≤ b) :
    0 ≤ cost w B b c := add_nonneg (base_nn S)
  (mul_nonneg (multiple_pos _ _ _).le (mul_nonneg (extra_nn _ v) (sq_nonneg _)))

theorem limit [Nonempty κ] [Nonempty ν] (w : Weighted.Constants S)
    (k : H ∈ F) (u : Expense.Controls H L S.L S.A S.c)
    (m : Localizes H V (Skew.demand d p q) b)
    (g₀ : Resolves B H V (index d p q) (power p q) c)
    (y : Idle H I) (x : Exposed H I (Lift.physical R) σ)
    (v : (Lift.physical R).Faithful) (z : Lift.Amplitude R P) :
    Turn.value H σ R ≤ multiple S B c * output H (rowMap H κ) (rowMap H ν) V P +
      cost w B b c * Grow.energy L R := by
  obtain ⟨U,T,t,j⟩ := u.prepared
  let f := fun ε => baseCost S * Grow.energy L R + multiple S B c *
      (output H (rowMap H κ) (rowMap H ν) V P +
        extra w b * Weighted.amount S H (Grow.energy L R) ε)
  have h : Continuous f := by unfold f Weighted.amount;fun_prop
  have o := Skew.at_origin h (fun _ η => estimate w k t j m g₀ y x v z η)
  refine o.trans_eq ?_
  unfold f cost Weighted.amount
  ring


end Gibbs.Scatter
