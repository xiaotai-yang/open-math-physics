import Gibbs.MovingMetric.Metric

/-! # The forward and reverse estimates for the actual moving metric -/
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

theorem two_sided [Nonempty κ] (b : Constants S) (k : H ∈ F)
    (c : Expense.Controls H L S.L S.A S.c)
    (j : (Lift.physical R).Faithful) (o : σ.Faithful) :
    value S.bins H R.mat ≤ production H σ (Lift.physical R) + Start.cost b * Grow.energy L R ∧
    production H σ (Lift.physical R) ≤ debt S.bins H R + Deposit.priceQ b *
      (value S.bins H R.mat + volume S.bins H R.mat) + Deposit.priceE b * Grow.energy L R := by
  obtain ⟨Y,z⟩ := Lift.purify R
  obtain ⟨U,T,t₀,m⟩ := c.prepared
  rw [read S.bins z]
  exact ⟨Start.pointwise b k t₀ m z.physical j o z (covers _ z),
    Deposit.upper b k c z.physical j o z (covers _ z) (jumps _ _)⟩

theorem initial [Nonempty κ] (b : Constants S) (k : H ∈ F)
    (c : Expense.Controls H L S.L S.A S.c) (j : ρ.Faithful) (o : σ.Faithful) :
    value S.bins H (Lift.initial ρ).mat ≤ Start.needed b * production H σ ρ := by
  rw [read S.bins (Lift.start ρ)]
  exact Start.initial b k c j o (covers _ (Lift.start ρ))

end Gibbs.MovingMetric
