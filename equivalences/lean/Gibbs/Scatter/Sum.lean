import Gibbs.Scatter.Site

/-! # Charge the entropy of all reset spins together -/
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

def baseCost (S : Setup F p q) := 3 * mass S * Weighted.coeff S
def multiplier (S : Setup F p q) (B : Binning.Bins r δ) (b : ℝ) :=
  96 * factor S B b ^ 2 * Weight.budget d ^ 2

lemma base_nn (S : Setup F p q) : 0 ≤ baseCost S :=
  mul_nonneg (mul_nonneg (by norm_num) (mass_nn _)) (sq_nonneg _)

lemma multiplier_nn (S : Setup F p q) (B : Binning.Bins r δ) (b : ℝ) :
    0 ≤ multiplier S B b :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)

lemma sum (I : Finset H.sites) (z : Prices H f g V Y X₀ N₀ m s)
    (a₀ : 0 ≤ a) (b₁ : 0 ≤ b) (c : ∑ i, Z₀ i ^ 2 ≤ t) :
    (∑ i : I, (a * Z₀ i.val ^ 2 + b * ApplyWeight.avg H i.val.val z.left (z.right i.val)^2)) ≤
      a*t + b*(Weight.budget d^2 * s) := by
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((subset (f:=fun i => Z₀ i ^ 2) (fun i => sq_nonneg _) I).trans c) a₀)
    (mul_le_mul_of_nonneg_left
      ((subset (f:=fun i => ApplyWeight.avg H i.val z.left (z.right i)^2)
        (fun i => sq_nonneg _) I).trans z.paid) b₁)


end Gibbs.Scatter
