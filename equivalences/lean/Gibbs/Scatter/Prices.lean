import Gibbs.Scatter.Total

/-! # Allocate a nonnegative site contribution to every weighted frequency cell -/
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

structure Prices (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (Y : Matrix μ κ ℂ) (X : H.sites → Op μ)
    (N : H.sites → Op κ) (m : ℕ) (s : ℝ) where
  left : H.sites → ℝ
  right : H.sites → ℝ
  left_nn : ∀ i, 0 ≤ left i
  right_nn : ∀ i, 0 ≤ right i
  combined : (∑ i, left i) + (∑ i, right i) ≤ s
  squares : ∀ (i : H.sites) (j : H.sites × Axis),
    Weighted.squares (Y*Yᴴ+X i) (Yᴴ*Y+N i) Y (row H f g V j) ≤
       (width i.val j.1.val ^ m)^2 * (left j.1 + right i)

def output (H : Sample d) (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (Y : Matrix μ κ ℂ) :=
  ∑ j, rate H f g V Y j

theorem prices [Nonempty μ] [Nonempty κ]
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (k : H ∈ F) (v : RealForm g) (w : Weighted.Constants S)
    (m : Localizes H V (Skew.demand d p q) b) (η : 0 ≤ ε) :
    Nonempty (Prices H f g V Y X₀ N₀ (power p q)
      (output H f g V Y + extra w b *
        Weighted.amount S H (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε)) := by
  refine ⟨⟨_,_,source_nn (nonnegative l k v w m η),center_nn _ _ _ η,?_,
    square l k v w m η⟩⟩
  rw [total]
  unfold Weighted.amount localCost
  rw [Finset.sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (S.budget t₀ h w.order f g) _)
    (extra_nn _ m.nonneg)) _


end Gibbs.Scatter
