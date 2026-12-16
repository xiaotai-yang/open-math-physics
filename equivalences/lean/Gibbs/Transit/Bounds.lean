import Gibbs.Transit.Sum

/-! # Both uniform differential bounds for the correction -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Transit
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

theorem derivatives [Nonempty κ] (e : Reach.Estimates F (ask d (FirstOrder.order d p q)) v a)
    (u : Reach.Estimates F (BlockFlow.level d q) r b) (o : step d ≤ q)
    (k : H ∈ F) (c : Expense.Controls H L S.L S.A S.c)
    (w : path H M₀ t = R.mat) (j : (Lift.physical R).Faithful) :
    AtMost (fun s => value S.bins H (path H M₀ s)) t
      (rate S v a r b * (value S.bins H R.mat + Grow.energy L R)) ∧
    AtMost (fun s => DriftMetric.extra S.bins H (path H M₀ s)) t
      (-PairGain.payment S.bins H R.mat + BlockFlow.variation S r b * Grow.energy L R) := by
  obtain ⟨l,f⟩ := BlockFlow.uniform u o k c R
  have n := DriftMetric.energy_nn c R
  have m := DriftMetric.control e k c o j n
  exact ⟨(full w j S.bins).trans
    (compare (MovingMetric.nonneg S.bins R j) n m l (BlockFlow.cost_nn _ _ u.coef)),
    (excess w j S.bins).trans (add_le_add le_rfl f)⟩


end Gibbs.Transit
