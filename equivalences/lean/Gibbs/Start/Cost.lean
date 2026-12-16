import Gibbs.Start.Metric

/-! # The static correction costs one squared profile per cell -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Start
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Flux Weighted Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ}

def fee (S : Setup F p q) :=
  (S.bins.points.card : ℝ) * (4 * cap S.bins d S.cutoff * S.C ^ 2)

lemma fee_nn (S : Setup F p q) : 0 ≤ fee S := by
  have := cap_nn S.bins d S.cutoff
  unfold fee
  positivity

lemma trace (l : S.Valid t₀ h f g x ε X N) :
    S.bins.points.card * Envelope.mass X ≤ fee S * S.profile t₀ h f g x ^ 2 := by
  have a := l.tests.mass l.shape l.order l.cost_nn l.row
  have t : Envelope.mass (0 : Op μ) = 0 := by simp [Envelope.mass]
  rw [t,mul_zero,add_zero] at a
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg S.bins.points.card)).trans_eq
  unfold fee
  ring

lemma one (l : S.Valid t₀ h f g i.val ε X N)
    {R : H.sites → Op μ} (m : Covers S.bins H f g Y R) (j : Axis) :
    amountAt S.bins H f g Y R (i,j) ≤
      2*squares (Y*Yᴴ+X) (Yᴴ*Y+N) Y (row H f g (i,j)) +
        fee S * S.profile t₀ h f g i.val ^ 2 := by
  unfold amountAt
  refine (Finset.sum_le_sum fun u b => ChangeLevel.at_source l.positive l.row.lower
    (l.col.base.trans l.col.lower) (m.positive i) (m.square (i,j) u b)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (squares_le S.bins H.energy (onsite H.sites (i,j)) (tensorOp f g) Y _ _)
      (by norm_num)) (trace l)

end Gibbs.Start
