import Gibbs.Transit.Uniform

/-! # Differentiate the physical entropy under any doubled evolution -/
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

def speed (H : Sample d) (K : Generator (Block H)) (σ : State κ)
    (R : State (Block H × κ)) :=
  let F := (Lift.physical R).eval log - (H.target.prod σ).eval log
  (R.mean (amplify K κ (channel H.Space κ F))).re

lemma linear {f : ℝ → Op μ} {X : Op μ} (h : HasDerivAt f X t)
    (g : Op μ →L[ℂ] Op κ) :
    HasDerivAt (fun s => g (f s)) (g X) t := by
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op μ)
  letI := IsScalarTower.restrictScalars ℝ ℂ (Op κ)
  exact (g.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma entropy_change {A T : State μ} (p : T.Faithful) (q : A.Faithful) (X : Op μ) :
    KernelFlow.change T.mat A.mat 0 X =
      (trace (X * (A.eval log - T.eval log))).re := by
  rw [KernelFlow.change,Skew.symm X,Ensemble.log_eq (Flux.faithful q),
    Ensemble.log_eq (Flux.faithful p),Skew.pair,Skew.pair,conjTranspose_sub,
    (Equilibrium.log_real A).eq,(Equilibrium.log_real T).eq,conjTranspose_zero,
    Matrix.zero_mul,trace_zero,Complex.zero_re,add_zero,trace_mul_comm]

lemma derivative (o : σ.Faithful) (j : (Lift.physical R).Faithful)
    (w : curve t = R.mat) (l : HasDerivAt curve (dual (amplify K₀ κ) R.mat) t) :
    HasDerivAt (fun s => Transit.entropy H σ (curve s)) (speed H K₀ σ R) t := by
  let g : BlockFlow.Transfer H.Space κ := block κ 1 1
  have v : g (curve t) = (Lift.physical R).mat := by rw [w];exact TraceDual.state _
  have f := H.target.prod_faithful σ H.faithful o
  have p : (g (curve t)).PosDef := v.symm ▸ Flux.faithful j
  have d := KernelFlow.divergence (hasDerivAt_const t (H.target.prod σ).mat) (linear l g)
    (Flux.faithful f) p
  rw [v,entropy_change f j] at d
  unfold g at d
  simp only [block,map_one,input_one,TraceDual.read,embedding_apply] at d
  simpa only [Transit.entropy,Transit.row,block,map_one,input_one] using d


end Gibbs.Turn
