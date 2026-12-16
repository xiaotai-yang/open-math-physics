import Gibbs.MovingMetric.Inputs

/-! # All three classes of terms are dominated by the same matrix -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.MovingMetric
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

lemma jumps (B : Binning.Bins r δ) (R : State (Block H × κ)) (i : H.sites) :
    Deposit.atSite H κ i R.mat ≤ pad B H R.mat i := by
  rw [pad,correction,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  exact (le_add_of_nonneg_right (squares_nn B R _ i)).trans
    (le_add_of_nonneg_right (squares_nn B R _ i))

lemma positive (B : Binning.Bins r δ) (R : State (Block H × κ)) (i : H.sites) :
    0 ≤ pad B H R.mat i := (Deposit.site_nn R i).trans (jumps B R i)

lemma cells (B : Binning.Bins r δ) (R : State (Block H × κ)) (i : H.sites) :
    squares B H κ id i R.mat ≤ pad B H R.mat i := by
  rw [pad,correction,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  exact (le_add_of_nonneg_left (Deposit.site_nn R i)).trans
    (le_add_of_nonneg_right (squares_nn B R _ i))

lemma drift (B : Binning.Bins r δ) (R : State (Block H × κ)) (i : H.sites) :
    squares B H κ (push H) i R.mat ≤ pad B H R.mat i := by
  rw [pad,correction,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  exact le_add_of_nonneg_left (add_nonneg (Deposit.site_nn R i) (squares_nn B R _ i))

lemma covers (B : Binning.Bins r δ) (z : Lift.Amplitude R P) :
    Start.Covers B H (leftOp H.Space κ) (leftOp H.Space ν) P (pad B H R.mat) := by
  apply Start.holds
  intro i
  apply le_trans _ (cells B R i)
  simp only [squares,ContinuousLinearMap.sum_apply,id_eq,TraceDual.square z]
  exact le_rfl

end Gibbs.MovingMetric
