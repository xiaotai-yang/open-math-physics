import Gibbs.MovingMetric.Volume

/-! # Use one weight at each center for an arbitrary family of annihilators -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.DriftMetric
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Weighted TraceDual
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
open MovingMetric
variable {X₀ I₀ : H.sites → Op μ} {N₀ : H.sites → Op κ} {V : H.sites → Op (Block H)}

def cost (S : Setup F p q) (H : Sample d) (a Q V E ε : ℝ) :=
  2 * (a^2 * ApplyWeight.multiplier S *
    (Q + V + ApplyWeight.overhead S * Weighted.amount S H E ε)) +
      Deposit.expense S * Weighted.coeff S * E

def total (H : Sample d) (Y : Matrix μ κ ℂ)
    (f : Op H.Space →⋆ₐ[ℂ] Op μ) (g : Op H.Space →⋆ₐ[ℂ] Op κ)
    (I₀ : H.sites → Op μ) (V : H.sites → Op (Block H)) :=
  ∑ i, Information.metric (Y*Yᴴ+I₀ i) (Y*Yᴴ) (Start.cross Y (tensorOp f g (V i)))

theorem test [Nonempty μ] [Nonempty κ]
    (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (k : H ∈ F) (v : RealForm g) (e : 0 ≤ ε) (s : step d ≤ q)
    (m : Start.Covers S.bins H f g Y I₀) (p₀ : (Y*Yᴴ).PosDef)
    (t : ∀ i, Tiny (Layout.data d) i.val (FirstOrder.order d p q) a (V i))
    (u : ∀ i, V i*(reference H).mat = 0)
    (r : ∀ i, Start.contains Y (I₀ i) (tensorOp f g (V i))) :
    total H Y f g I₀ V ≤ cost S H a (Start.potential S.bins H f g Y I₀)
      (∑ i, Envelope.mass (I₀ i)) (Smear.totalCost w₀ (LocalError.prepared f g h t₀)) ε := by
  have y := ApplyWeight.family l k v e s m p₀ V t u
  have b := Deposit.combined l s
  unfold total
  refine (sum_le_sum (s:=univ) fun i _ =>
    ChangeLevel.at_source p₀ (l i).row.lower ((l i).col.base.trans (l i).col.lower)
      (m.positive i) (r i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left y (by norm_num)) b

end Gibbs.DriftMetric
