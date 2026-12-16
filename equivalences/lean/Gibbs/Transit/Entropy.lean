import Gibbs.Transit.Paths

/-! # Derivative of the auxiliary divergence with the full dissipation retained -/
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

lemma interior (w : path H M₀ t = R.mat) (p : (Lift.physical R).Faithful) :
    (row H (path H M₀ t)).PosDef := by
  rw [w,row,TraceDual.state]
  exact Flux.faithful p

lemma enlarged (w : path H M₀ t = R.mat) (p : (Lift.physical R).Faithful)
    (B : Binning.Bins r δ) (i : H.sites) :
    (expanded B H (path H M₀ t) i).PosDef := by
  exact (interior w p).add_posSemidef
    (Matrix.nonneg_iff_posSemidef.mp (by rw [w];exact MovingMetric.positive _ _ _))

def surplus (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) (i : H.sites) :=
  Information.divergence (row H M) (expanded B H M i)

def allowance (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) (i : H.sites) :=
  -PairGain.dissipation (amplify H.sampler κ) (row H M) (pad B H M i)
  + trNorm (BlockFlow.change H M (MovingMetric.correction B H κ i))

lemma surplus_change (w : path H M₀ t = R.mat) (p : (Lift.physical R).Faithful)
    (B : Binning.Bins r δ) (i : H.sites) :
    AtMost (fun s => surplus B H (path H M₀ s) i) t (allowance B H R.mat i) := by
  have l : row H (path H M₀ t) ≤ expanded B H (path H M₀ t) i :=
    le_add_of_nonneg_right (by rw [w];exact MovingMetric.positive _ _ _)
  obtain ⟨v,h,k⟩ := CommonFlow.extra (both B H M₀ i t) (physical H M₀ t)
    (enlarged w p B i) (interior w p) l
  rw [w] at k
  rw [allowance,PairGain.dissipation,neg_neg]
  exact ⟨v,h,k⟩

theorem excess (w : path H M₀ t = R.mat) (p : (Lift.physical R).Faithful)
    (B : Binning.Bins r δ) :
    AtMost (fun s => DriftMetric.extra B H (path H M₀ s)) t
      (-PairGain.payment B H R.mat + BlockFlow.changes B H R.mat) := by
  have z := collect univ (fun i s => surplus B H (path H M₀ s) i)
    (allowance B H R.mat) (fun i _ => surplus_change w p B i)
  simp only [allowance,sum_add_distrib,sum_neg_distrib] at z
  exact z


end Gibbs.Transit
