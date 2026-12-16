import Gibbs.Transit.Faithful
import Gibbs.Equilibrium.Logarithm

/-! # Entropy decreases along a stationary Schwarz flow -/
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

lemma pull {K : Generator μ} {A B : State μ} (h : Schwarz (flow K t))
    (v : Evolves K t A B) : Gibbs.Trial.Pull (flow K t) A.mat B.mat := by
  have z : dual (flow K t) A.mat = B.mat := by
    apply Recovery.trace_identifies
    intro X
    rw [TraceDual.read]
    exact (v X).symm
  rw [←z]
  exact CommonFlow.pull h _

lemma decrease {K : Generator μ} {A B T : State μ} (l : CommonFlow.Good K)
    (u : Stationary K T) (z : 0 ≤ t) (v : Evolves K t A B) (k : A.Faithful)
    (p : T.Faithful) : B.entropy T ≤ A.entropy T := by
  have o := l.schwarz z
  have f : Evolves K t T T := fun X => (flow_stationary K u t X).symm
  have b := faithful (l.positive z) v k
  have g := Flux.faithful p
  have q := Flux.faithful k
  have r := Flux.faithful b
  rw [←Ensemble.reference r g,←Ensemble.reference q g]
  exact Gibbs.Trial.processes o g q g r (pull o f) (pull o v)

lemma production {A T : State μ} (K : Generator μ) (p : T.Faithful) (q : A.Faithful) :
    KernelFlow.change T.mat A.mat 0 (dual K A.mat) =
      -Production.rate K T A := by
  rw [KernelFlow.change,Skew.symm (dual _ _),Ensemble.log_eq (Flux.faithful q),
    Ensemble.log_eq (Flux.faithful p),Skew.pair,Skew.pair,conjTranspose_sub,
    (Equilibrium.log_real A).eq,(Equilibrium.log_real T).eq,conjTranspose_zero,
    Matrix.zero_mul,trace_zero,Complex.zero_re,add_zero,trace_mul_comm,TraceDual.read,
    Production.rate,neg_neg]
  rfl


end Gibbs.Transit
