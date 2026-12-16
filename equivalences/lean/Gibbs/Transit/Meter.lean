import Gibbs.Transit.Data

/-! # The fourth derivative is linear in the lifted state -/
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

open Rotation

def meter (H : Sample d) (L : H.sites → Op (Block H)) (M : Op (Block H × κ)) :=
  (trace (M * leftOp (Block H) κ (Grow.meter L))).re

lemma measured (H : Sample d) (L : H.sites → Op (Block H)) (R : State (Block H × κ)) :
    meter H L R.mat = Grow.energy L R := rfl

lemma measured_change (H : Sample d) (L : H.sites → Op (Block H))
    (M : Op (Block H × κ)) (t : ℝ) :
    HasDerivAt (fun s => meter H L (path H M s))
      (meter H L (dual (amplify (Synthesis.sampler H) κ) (path H M t))) t := by
  let A := leftOp (Block H) κ (Grow.meter L)
  let T := (Production.tr (Block H × κ)).comp (LinearMap.mulRight ℂ A).toContinuousLinearMap
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op (Block H × κ))
  letI := IsScalarTower.restrictScalars ℝ ℂ ℂ
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (TraceDual.derivative (amplify (Synthesis.sampler H) κ) M t))

lemma measured_bound (e : Grow.Estimate F C c K) (k : H ∈ F)
    (y : Expense.Controls H L b C c)
    (R : State (Block H × κ)) :
    meter H L (dual (amplify (Synthesis.sampler H) κ) R.mat) ≤ K * Grow.energy L R := by
  obtain ⟨U,T,m,g⟩ := y.prepared
  have l := e k m g (R.onAlgebra (leftOp (Block H) κ))
  rw [wt,wt,State.onAlgebra_mean,State.onAlgebra_mean,Double.left_test,Double.left_test] at l
  rw [meter,TraceDual.read,Double.left_test,amplify_tensor]
  exact l

theorem growth (e : Grow.Estimate F C c K) (k : H ∈ F) (c₀ : Expense.Controls H L b C c)
    (w : path H M₀ t = R.mat) :
    AtMost (fun s => meter H L (path H M₀ s)) t (K * Grow.energy L R) := by
  refine ⟨_,measured_change _ _ _ _,?_⟩
  rw [w]
  exact measured_bound e k c₀ _


end Gibbs.Transit
