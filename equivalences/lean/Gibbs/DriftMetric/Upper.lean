import Gibbs.DriftMetric.Theorem
import Gibbs.PairGain.Payment

/-! # A pointwise entropy-production bound prior to integrating the path -/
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

def lossRate (b : Constants S) (v a : ℝ) :=
  Deposit.priceQ b + (36+Deposit.priceQ b)*MovingMetric.fee S v a + Deposit.priceE b

lemma lossRate_nn (b : Constants S) (v a : ℝ) : 0 ≤ lossRate b v a :=
  add_nonneg (add_nonneg (Deposit.priceQ_nn _) (mul_nonneg
    (add_nonneg (by norm_num) (Deposit.priceQ_nn _)) (MovingMetric.fee_nn _ _ _))) (Deposit.priceE_nn _)

theorem upper [Nonempty κ] (b : Constants S)
    (e : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (j : (Lift.physical R).Faithful) (o : σ.Faithful) :
    production H σ (Lift.physical R) ≤ 2 * PairGain.payment S.bins H R.mat +
      lossRate b v a * (value S.bins H R.mat + Grow.energy L R) := by
  have m := (two_sided b k c j o).2
  have t := PairGain.paid S.bins j
  have y := trace_bound e b.order k c R
  have z := add_nonneg (by norm_num : (0:ℝ) ≤ 36) (Deposit.priceQ_nn b)
  have u := mul_le_mul_of_nonneg_left y z
  have w := mul_nonneg (add_nonneg (mul_nonneg z (MovingMetric.fee_nn S v a)) (Deposit.priceE_nn b))
    (MovingMetric.nonneg S.bins R j)
  have l := mul_nonneg (Deposit.priceQ_nn b) (energy_nn c R)
  unfold lossRate
  linarith only [m,t,u,w,l]

end Gibbs.DriftMetric
