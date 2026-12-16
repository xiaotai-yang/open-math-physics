import Gibbs.Transit.Meter

/-! # The derivative of physical entropy is the actual production rate with a minus sign -/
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

def entropy (H : Sample d) (σ : State κ) (M : Op (Block H × κ)) :=
  Information.divergence (row H M) (H.target.prod σ).mat

lemma actual (j : (Lift.physical R).Faithful) (o : σ.Faithful) :
    entropy H σ R.mat = (Lift.physical R).entropy (H.target.prod σ) := by
  rw [entropy,row,TraceDual.state]
  exact Ensemble.reference (Flux.faithful j) (Flux.faithful (H.target.prod_faithful σ H.faithful o))

theorem exact_rate (w : path H M₀ t = R.mat) (j : (Lift.physical R).Faithful)
    (o : σ.Faithful) :
    HasDerivAt (fun s => entropy H σ (path H M₀ s))
      (-Weighted.production H σ (Lift.physical R)) t := by
  have f := H.target.prod_faithful σ H.faithful o
  have e := KernelFlow.divergence (hasDerivAt_const t (H.target.prod σ).mat) (physical H M₀ t)
    (Flux.faithful f) (interior w j)
  rw [w,row,TraceDual.state,flowMap,production _ f j] at e
  exact e

lemma original (j : ρ.Faithful) (o : σ.Faithful) :
    entropy H σ (path H (Lift.initial ρ).mat 0) = ρ.entropy (H.target.prod σ) := by
  rw [entropy,path,TraceDual.starts,row,TraceDual.state,Lift.original]
  exact Ensemble.reference (Flux.faithful j) (Flux.faithful (H.target.prod_faithful σ H.faithful o))


end Gibbs.Transit
