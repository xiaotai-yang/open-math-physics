import Gibbs.Scatter.Prices

/-! # One bound for every packet at any distance -/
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

def packet (B : Binning.Bins r δ) (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (j : H.sites × Axis) (u : ℝ) :=
  tensorOp f g (V (Binning.packet B H.energy (onsite H.sites j) u))

lemma Prices.packet_le (l : Prices H f g V Y X₀ N₀ m s)
    (B : Binning.Bins r δ) (i : H.sites) (j : H.sites × Axis) (h : u ∈ B.points) :
    Flux.squareAt (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) Y (packet B H f g V j u) ≤
      (width i.val j.1.val ^ m * √(l.left j.1+l.right i))^2 := by
  have z := Start.squares_le B H.energy (onsite H.sites j) ((tensorOp f g).comp V)
    Y (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i)
  rw [mul_pow,Real.sq_sqrt (add_nonneg (l.left_nn _) (l.right_nn _))]
  refine le_trans ?_ (z.trans (l.squares i j))
  let k (v : ℝ) := Flux.squareAt (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) Y (packet B H f g V j v)
  have n : ∀ v ∈ B.points, 0 ≤ k v := fun _ _ => sq_nonneg _
  exact Finset.single_le_sum n h

lemma Prices.paid (l : Prices H f g V Y X₀ N₀ m s) :
    ∑ i : H.sites, ApplyWeight.avg H i.val l.left (l.right i)^2 ≤ Weight.budget d ^ 2 * s :=
  (ApplyWeight.total_sq l.left_nn l.right_nn).trans
    (mul_le_mul_of_nonneg_left l.combined (sq_nonneg _))


end Gibbs.Scatter
