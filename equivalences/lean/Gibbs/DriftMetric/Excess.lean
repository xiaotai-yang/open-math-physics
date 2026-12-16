import Gibbs.DriftMetric.Sum

/-! # The correction divergence is nonnegative and costs at most its mass -/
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

open Direct Rotation
lemma energy_nn [Nonempty κ] (c : Expense.Controls H L b C a) (R : State (Block H × κ)) :
    0 ≤ Grow.energy L R := by
  obtain ⟨P,z⟩ := Lift.purify R
  obtain ⟨U,T,t,m⟩ := c.prepared
  rw [Grow.amplitude t m z,Smear.totalCost]
  exact sum_nonneg fun _ _ => wt_nonneg _ (miss_proj _ _ _)

def extra (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) :=
  let D := TraceDual.block κ 1 1 M
  ∑ i, Information.divergence D (D + pad B H M i)

theorem extra_range (B : Binning.Bins r δ) (j : (Lift.physical R).Faithful) :
    0 ≤ extra B H R.mat ∧ extra B H R.mat ≤ MovingMetric.volume B H R.mat := by
  have t := Flux.faithful j
  simp only [extra,TraceDual.state]
  exact ⟨sum_nonneg fun i _ => Information.divergence_nonneg t
    (t.add_posSemidef (Matrix.nonneg_iff_posSemidef.mp (MovingMetric.positive B R i))),
      sum_le_sum fun i _ => Information.bound t (MovingMetric.positive B R i)⟩

end Gibbs.DriftMetric
