import Gibbs.BlockFlow.Correction

/-! # Sum the errors using the same local profile as in the initial entropy bound -/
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

def localCost (B : Binning.Bins r δ) (d q : ℕ) (v a : ℝ) :=
  2 * (crossCost d q v a * size v a) + padCost B d q v a

lemma localCost_nn (B : Binning.Bins r δ) (d q : ℕ) (v : ℝ) (l : 0 < a) :
    0 ≤ localCost B d q v a :=
  add_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (crossCost_nn _ _ _ _) (size_pos _ l).le)) (padCost_nn _ _ _ _ l)

def error (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) (i : H.sites)
    (j : Axis) (u : ℝ) :=
  2 * trNorm (remainder H M (cell B H i j u) 1) + trNorm (change H M (MovingMetric.correction B H κ i))

lemma error_bound [Nonempty κ] (e : Reach.Estimates F (level d q) v a) (k : H ∈ F)
    (z : Lift.Amplitude R P) (s : Shape q χ) (h : Reading H P q χ)
    (B : Binning.Bins r δ) (i : H.sites) (j : Axis) (u : ℝ) :
    error B H R.mat i j u ≤ localCost B d q v a * χ i.val^2 := by
  have e' := lower e (MovingMetric.enough d (depth d q))
  have y := cross e' k z s h (small_cell e' k B i j u) (cell_vanish B H i j u)
  rw [localCost,add_mul,mul_assoc 2]
  exact add_le_add (mul_le_mul_of_nonneg_left y (by norm_num)) (correction_bound e k z s h B i)

def errors (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) :=
  ∑ j : H.sites × Axis, ∑ u ∈ B.points, error B H M j.1 j.2 u

def changes (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) :=
  ∑ i, trNorm (change H M (MovingMetric.correction B H κ i))


end Gibbs.BlockFlow
