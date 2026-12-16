import Gibbs.BlockFlow.Package

/-! # Transport every term of the positive correction once -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.BlockFlow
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

def level (d q : ℕ) := ask d (depth d q)
def padCost (B : Binning.Bins r δ) (d q : ℕ) (v a : ℝ) :=
  MovingMetric.charge B d (depth d q) v a * squareCost d q v a

lemma padCost_nn (B : Binning.Bins r δ) (d q : ℕ) (v : ℝ) (l : 0 < a) :
    0 ≤ padCost B d q v a :=
  mul_nonneg (charge_nn _ _ _ _ _) (squareCost_nn _ _ _ l)

theorem correction_bound [Nonempty κ] (e : Reach.Estimates F (level d q) v a) (k : H ∈ F)
    (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (B : Binning.Bins r δ) (i : H.sites) :
    trNorm (change H R.mat (correction B H κ i)) ≤ padCost B d q v a * χ i.val^2 := by
  have e' := lower e (MovingMetric.enough d (depth d q))
  have f : trNorm (change H R.mat (Deposit.atSite H κ i)) ≤
      3 * ApplyWeight.integralFee v a * (squareCost d q v a * χ i.val^2) := by
    rw [Deposit.atSite,change_sum,mul_assoc]
    exact (sum_norm _ _).trans (axes (frequency e' k z s h i))
  have y := batch_cost (i:=i) (B:=B) e' k z s h id (small_cell e' k B i) (cell_vanish B H i)
  have l := batch_cost (i:=i) (B:=B) e' k z s h (push H) (drift_tiny e k B i)
    (fun j r => push_vanish (cell_vanish B H i j r))
  rw [MovingMetric.correction,change_add,change_add,padCost,mul_assoc,MovingMetric.charge,add_mul,add_mul]
  exact (trNorm_add_le _ _).trans
    (add_le_add ((trNorm_add_le _ _).trans (add_le_add f y)) l)


end Gibbs.BlockFlow
