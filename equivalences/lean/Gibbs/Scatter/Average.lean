import Gibbs.Scatter.Resolve

/-! # Bound one arbitrary local annihilator by the summable average -/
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

def factor (S : Setup F p q) (B : Binning.Bins r δ) (b : ℝ) :=
  ApplyWeight.count B * (ApplyWeight.cost S * b)

theorem average [Nonempty μ] [Nonempty κ]
    (l : S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (z : Prices H f g V Y X₀ N₀ m s)
    (g₀ : Resolves B H V (index d p q) m b)
    (y : Tiny (Layout.data d) i.val (depth d (index d p q) m) a A)
    (v : A * (reference H).mat = 0) :
    matHsNorm (root (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) * (tensorOp f g A * vec Y)) ≤
      (ApplyWeight.count B * (ApplyWeight.cost S * (a*b))) *
        ApplyWeight.avg H i.val z.left (z.right i) := by
  obtain ⟨L,t,u⟩ := g₀ i y v
  rw [u,mapped]
  apply ApplyWeight.assemble
  intro x j v h
  exact transfer l z B (x,j) h (t x j v)

theorem one [Nonempty μ] [Nonempty κ]
    (l : S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (z : Prices H f g V Y X₀ N₀ m s)
    (g₀ : Resolves B H V (index d p q) m b)
    (y : Tiny (Layout.data d) i.val (depth d (index d p q) m) a A)
    (v : A * (reference H).mat = 0) :
    Flux.squareAt (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) Y (tensorOp f g A) ≤
      a^2 * (factor S B b ^ 2 * ApplyWeight.avg H i.val z.left (z.right i)^2) := by
  rw [← ApplyWeight.norm]
  apply (pow_le_pow_left₀ (matHsNorm_nonneg _) (average l z g₀ y v) 2).trans_eq
  unfold factor
  ring


end Gibbs.Scatter
