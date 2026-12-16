import Gibbs.Turn.Memory

/-! # Mixtures of the full doubled state induce exactly the desired physical mixtures -/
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

abbrev regularize (H : Sample d) (T : State κ) (R : State (Block H × κ)) (δ : ℝ) :=
  Decay.mix ((reference H).prod T) R δ

lemma initial_mix (g : δ ∈ Icc (0:ℝ) 1) :
    (Lift.physical (regularize H T₀ R δ)).Mixture δ (H.target.prod T₀) (Lift.physical R) := by
  intro X
  rw [Lift.physical,Lift.physical,State.onAlgebra_mean,State.onAlgebra_mean,
    regularize,Decay.is_mix _ _ g]
  rw [←reference_row H]

lemma rotated_mix (h : Triple.turn e (reference H).mat = (reference H).mat)
    (g : δ ∈ Icc (0:ℝ) 1) :
    (Lift.physical (rotate e (regularize H T₀ R δ))).Mixture δ
      (H.target.prod T₀) (Lift.physical (rotate e R)) := by
  intro X
  rw [Lift.physical,Lift.physical,State.onAlgebra_mean,State.onAlgebra_mean,
    rotate,rotate,Patch.state_mean,Patch.state_mean,regularize,Decay.is_mix _ _ g,
    ←after_rotation h,rotate,Patch.state_mean]

lemma entropy_mix (t : T₀.Faithful) (o : σ.Faithful)
    (g : δ ∈ Ioc (0:ℝ) 1) (h : (Lift.physical R).Mixture δ (H.target.prod T₀) ρ) :
    Transit.entropy H σ R.mat = (Decay.mix (H.target.prod T₀) ρ δ).entropy (H.target.prod σ) := by
  have f := H.target.prod_faithful T₀ H.faithful t
  have y : (Lift.physical R).mat = (Decay.mix (H.target.prod T₀) ρ δ).mat := by
    apply Recovery.trace_identifies
    intro X
    exact (h X).trans ((Decay.is_mix _ _ ⟨g.1.le,g.2⟩) X).symm
  rw [Transit.entropy,Transit.row,TraceDual.state,y]
  exact Ensemble.reference (Flux.faithful (Decay.mix_faithful f _ g))
    (Flux.faithful (H.target.prod_faithful σ H.faithful o))


end Gibbs.Turn
