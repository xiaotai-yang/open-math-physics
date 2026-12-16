import Gibbs.Scatter.Density

/-! # Use a positive coefficient without requiring a nonempty bin list -/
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

lemma Prices.nn (z : Prices H f g V Y X₀ N₀ m s) : 0 ≤ s :=
  (add_nonneg (sum_nonneg fun _ _ => z.left_nn _) (sum_nonneg fun _ _ => z.right_nn _)).trans
    z.combined

def multiple (S : Setup F p q) (B : Binning.Bins r δ) (c : ℝ) :=
  1 + multiplier S B c

lemma multiple_pos (S : Setup F p q) (B : Binning.Bins r δ) (c : ℝ) :
    0 < multiple S B c := add_pos_of_pos_of_nonneg zero_lt_one (multiplier_nn _ _ _)

theorem estimate [Nonempty κ] [Nonempty ν] (w : Weighted.Constants S)
    (k : H ∈ F) (t₀ : Reduction.Ready w₀ U τ S.A S.c)
    (j : ∀ i : H.sites, Direct.Readout w₀ U τ i.val (L i))
    (m : Localizes H V (Skew.demand d p q) b)
    (g₀ : Resolves B H V (index d p q) (power p q) c)
    (y : Idle H I) (x : Exposed H I (Lift.physical R) σ)
    (v : (Lift.physical R).Faithful) (z : Lift.Amplitude R P) (η : 0 < ε) :
    Turn.value H σ R ≤ baseCost S * Grow.energy L R + multiple S B c *
      (output H (rowMap H κ) (rowMap H ν) V P +
        extra w b * Weighted.amount S H (Grow.energy L R) ε) := by
  have p := Flux.faithful v
  have q₀ := p
  rw [z.physical] at p
  obtain ⟨D,T,l⟩ := Weighted.choose_levels k (RealForm.left (μ:=ν)) η p z.unit t₀ (rowMap H κ)
  obtain ⟨t⟩ := prices l k RealForm.left w m η.le
  rw [Grow.amplitude t₀ j z]
  exact (density l t g₀ y x z.physical q₀ w.order).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) t.nn) _)


end Gibbs.Scatter
