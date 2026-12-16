import Gibbs.Transit.Scalar

/-! # Physical entropy loss along the actual doubled trajectory -/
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
variable {Ξ : ℝ → State (Block H × κ)} {l : Data S}

def Data.coefficient (l : Data S) (t : ℝ) :=
  exp (5*l.clock*t) * (Start.needed l.weighted +
    (2*MovingMetric.fee S l.v l.a + Start.needed l.weighted + 1) * (S.L/π))

lemma Data.coefficient_pos (l : Data S) (t : ℝ) : 0 < l.coefficient t := by
  have := Start.needed_pos l.weighted
  have := MovingMetric.fee_nn S l.v l.a
  have := S.factor
  unfold coefficient
  positivity

theorem Data.loss [Nonempty κ] (l : Data S) (k : H ∈ F)
    (c : Expense.Controls H L S.L S.A S.c)
    (j : ρ.Faithful) (o : σ.Faithful) (y : Run H ρ Ξ) (b : 0 ≤ t) :
    ρ.entropy (H.target.prod σ) - (Lift.physical (Ξ t)).entropy (H.target.prod σ) ≤
      l.coefficient t * Weighted.production H σ ρ := by
  have a (s : ℝ) (v : 0 ≤ s) : path H (Lift.initial ρ).mat s = (Ξ s).mat := TraceDual.run y v
  have m (s : ℝ) (v : 0 ≤ s) := l.rates k c (a s v) (positive j y v) o
  rw [←original j o,←actual (positive j y b) o,←a t b]
  apply integrate b l.clock_pos.le m (fun _ => difference j o y)
    (fun _ => close S c j y) _ _ _ (MovingMetric.fee_nn S l.v l.a) (Start.needed_pos l.weighted).le
  · rw [a 0 le_rfl,measured]
    exact (DriftMetric.extra_range _ (positive j y le_rfl)).2.trans
      (trace_bound l.first l.weighted.order k c _)
  · rw [path,TraceDual.starts]
    exact MovingMetric.initial l.weighted k c j o
  · rw [path,TraceDual.starts,measured]
    exact Start.failures c j o


end Gibbs.Transit
