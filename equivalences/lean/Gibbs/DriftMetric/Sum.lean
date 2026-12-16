import Gibbs.DriftMetric.Cells

/-! # The sum of drift metrics is controlled by the moving metric and the failure count -/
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

def coefficient (S : Setup F p q) (v a : ℝ) :=
  let b := driftSize d (FirstOrder.order d p q) v a
  count S.bins * (rate S b + offset S v a b)

lemma coefficient_nn (S : Setup F p q) (v a : ℝ) : 0 ≤ coefficient S v a :=
  mul_nonneg (count_nn S.bins) (add_nonneg (rate_nn _ _) (offset_nn _ _ _ _))

lemma combine (S : Setup F p q) (v a : ℝ) {E Q : ℝ} (w : 0 ≤ E) (j : 0 ≤ Q) :
    let b := driftSize d (FirstOrder.order d p q) v a
    count S.bins * (rate S b * Q + offset S v a b * E) ≤ coefficient S v a * (Q+E) := by
  intro b
  unfold coefficient
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right w) (rate_nn _ _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left j) (offset_nn _ _ _ _))) (count_nn _)

theorem control [Nonempty κ] (e : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (w : step d ≤ q) (j : (Lift.physical R).Faithful) (y : 0 ≤ Grow.energy L R) :
    driftLoad S.bins H R.mat ≤
      coefficient S v a * (value S.bins H R.mat + Grow.energy L R) := by
  apply le_trans _ (combine S v a y (MovingMetric.nonneg S.bins R j))
  refine rearrange _ H (fun i m u => atIndex S.bins H R.mat i
    (MovingMetric.push H (cell S.bins H i m u))) ?_
  intro m u l
  exact direction e k c w j (fun i => drift_tiny e k S.bins i m u)
    (fun i => push_vanish (cell_vanish S.bins H i m u))
    (fun i => dominated _ (MovingMetric.drift S.bins R i) m u l)

end Gibbs.DriftMetric
