import Gibbs.Scatter.Packet

/-! # The inverse-distance moment absorbs the loss of moving the center -/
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

theorem transfer [Nonempty μ] [Nonempty κ]
    (l : S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (z : Prices H f g V Y X₀ N₀ m s) (B : Binning.Bins r δ)
    (j : H.sites × Axis) (y : u ∈ B.points)
    (k : Tiny (Layout.data d) i.val (index d p q)
      (a*Weight.w (m+step d) i.val j.1.val) A) :
    matHsNorm (root (Y*Yᴴ+X₀ i) (Yᴴ*Y+N₀ i) *
      ((tensorOp f g A*packet B H f g V j u)*vec Y)) ≤
      ApplyWeight.cost S*a*(Weight.w (step d) i.val j.1.val *
        √(z.left j.1+z.right i)) := by
  have e := Weight.pos i.val j.1.val
  apply (ApplyWeight.product l.left l.right.posSemidef _ _ _
    (ApplyWeight.coefficient l k) (z.packet_le B i j y) (by positivity)).trans_eq
  exact ApplyWeight.simplify _ _ _ _ _ _ _

lemma mapped (B : Binning.Bins r δ) (H : Sample d)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (L : Direction.Native H) :
    tensorOp f g (V (Direction.natural B H L)) =
      FirstOrder.assemble (H:=H) B (fun y j u ↦ tensorOp f g (V (L y j u)))
        (fun y j u ↦ packet B H f g V (y,j) u) := by
  simp only [Direction.natural,map_sum,map_mul,FirstOrder.assemble]
  rfl


end Gibbs.Scatter
