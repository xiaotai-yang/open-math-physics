import Gibbs.Turn.Smoothing

/-! # The smoothing scales the energy exactly at every memory size -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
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
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}
open Rotation
variable {W : Op (Block H)} {e : W ∈ unitary _} {ξ : State (Block H)}
  {η : State (Block H × κ)} {Q : Op μ} {V : Op μ} {P₀ : State (μ × κ)}
variable {Z₀ : ℝ → Op μ} {U₀ : ℝ → Op (Block H)} {time : ℝ}
open Filter Set
open scoped Topology
variable {T₀ : State κ}

lemma no_failure (c : Expense.Controls H L s C v) (T : State κ) :
    Grow.energy L ((reference H).prod T) = 0 := by
  obtain ⟨U,τ,t,h⟩ := c.prepared
  have l (i : H.sites) : (reference H).mean (L i) = 0 := by
    rw [State.mean,trace_mul_comm,Grow.kernel t (h i),trace_zero]
  rw [Grow.energy,wt,left_test,State.prod_mean,Grow.meter,Parent.mean_sum]
  simp [l]

lemma energy_mix (c : Expense.Controls H L s C v) (g : δ ∈ Icc (0:ℝ) 1)
    (T : State κ) (R : State (Block H × κ)) :
    Grow.energy L (regularize H T R δ) = (1-δ) * Grow.energy L R := by
  have l := (Decay.is_mix ((reference H).prod T) R g).re (leftOp (Block H) κ (Grow.meter L))
  change Grow.energy L (regularize H T R δ) =
    δ * Grow.energy L ((reference H).prod T) + (1-δ) * Grow.energy L R at l
  rwa [no_failure c,mul_zero,zero_add] at l

lemma regular (l : Route H p q a r time W) (t : T₀.Faithful)
    (g : δ ∈ Ioc (0:ℝ) 1) (R : State (Block H × κ)) :
    ∀ s ∈ Set.Icc 0 time, (Lift.physical (rotate (l.unit s) (regularize H T₀ R δ))).Faithful :=
  fun s h ↦ Decay.faithful_of_mix
    (rotated_mix (l.localize s h).fixed ⟨g.1.le,g.2⟩) (H.target.prod_faithful _ H.faithful t)
    g.1 g.2


end Gibbs.Turn
