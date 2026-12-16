import Gibbs.Deposit.Surplus

/-! # The sum of the static trace errors has no volume factor -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Deposit
open Alignment Double CkgGap FirstOrder Register Purity Sandwich FinitePatch Weight
open CompactChange Detector LocalError Information
variable {μ κ ι ν : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
  {Y Z : Matrix μ κ ℂ} {M X : Op μ} {N : Op κ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y z : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {S : Setup F p q} {t₀ : Reduction.Ready w₀ U τ S.A S.c}
  {h : unitVec (vec Y)} {i : H.sites}
  {B : Binning.Bins r δ} {R : H.sites → Op μ} {j : H.sites × Axis}
  {D W : Op (μ × κ)}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}

def expense (S : Setup F p q) := 4 * cap S.bins d S.cutoff * S.C^2

lemma expense_nn (S : Setup F p q) : 0 ≤ expense S :=
  mul_nonneg (mul_nonneg (by norm_num) (cap_nn _ _ _)) (sq_nonneg _)

lemma static (l : S.Valid t₀ h f g x ε X N) :
    Envelope.mass X ≤ expense S * S.profile t₀ h f g x ^2 := by
  have t := l.tests.mass l.shape l.order l.cost_nn l.row
  apply t.trans_eq
  rw [show Envelope.mass (0 : Op μ) = 0 by simp [Envelope.mass],expense]
  ring

lemma combined (l : ∀ i : H.sites, S.Valid t₀ h f g i.val ε (X₀ i) (N₀ i))
    (v : step d ≤ q) :
    ∑ i, Envelope.mass (X₀ i) ≤ expense S * Weighted.coeff S *
      Smear.totalCost w₀ (LocalError.prepared f g h t₀) := by
  apply (sum_le_sum (s:=univ) fun i _ => static (l i)).trans
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.budget t₀ h v f g) (expense_nn _)

end Gibbs.Deposit
