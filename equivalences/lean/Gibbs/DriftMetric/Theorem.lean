import Gibbs.DriftMetric.Excess

/-! # Simultaneous uniform trace and drift bounds for the physical correction -/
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

theorem uniform (S : Setup F p q) (v : Regular F) (s : step d ≤ q) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ {H : Sample d}, H ∈ F → ∀ {L : H.sites → Op (Block H)}, Expense.Controls H L S.L S.A S.c →
        ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
          (R : State (Block H × κ)),
        MovingMetric.volume S.bins H R.mat ≤ a * Grow.energy L R ∧
        ((Lift.physical R).Faithful →
          0 ≤ extra S.bins H R.mat ∧ extra S.bins H R.mat ≤ a * Grow.energy L R ∧
          driftLoad S.bins H R.mat ≤ b * (value S.bins H R.mat + Grow.energy L R)) := by
  obtain ⟨r,u,e⟩ := Reach.uniform v (ask d (FirstOrder.order d p q))
  refine ⟨MovingMetric.fee S r u,coefficient S r u,MovingMetric.fee_nn _ _ _,
    coefficient_nn _ _ _,?_⟩
  intro H k L c κ _ _ _ R
  have y := trace_bound e s k c R
  exact ⟨y,fun j => ⟨(extra_range S.bins j).1,(extra_range S.bins j).2.trans y,
    control e k c s j (energy_nn c R)⟩⟩

end Gibbs.DriftMetric
