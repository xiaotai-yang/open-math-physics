import Gibbs.Rotated.Transport

/-! # Duality and the trajectory under conjugation -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Rotated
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

variable {e : H.sites × Axis} {W : Op (Block H)} {w : W ∈ unitary _}
  {V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)} {M₁ : H.sites → Op μ}
  {M₂ : H.sites → Op κ} {α β γ : ℝ} {b₀ : Site d → ℝ}
  {Z₀ : H.sites → ℝ} {A₀ : Op (μ × κ)}
variable {w₁ : Weighted.Constants S} {v₀ : H.sites × Axis → ℝ}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}
open Rotation Triple
variable {Z₀ : Op μ} {K₀ : Generator (Block H)} {P₀ : Op (H.Space × κ)}
  {Ξ : ℝ → State (Block H × κ)} {I : Finset H.sites}
  {Ω₀ : State (Block H × κ)} {T₀ : State κ}

lemma pairing (u : Z₀ ∈ unitary _) (P X : Op μ) :
    trace (Triple.turn u P * X) = trace (P * Triple.pull u X) := by
  rw [turn_apply,pull_apply,act,back,Matrix.mul_assoc Z₀ P,
    Matrix.mul_assoc Z₀,trace_mul_comm Z₀]
  simp only [Matrix.mul_assoc]

lemma move_dual (u : Z₀ ∈ unitary _) (L : Generator μ) (P : Op μ) :
    Triple.turn u (dual L P) = dual (move u L) (Triple.turn u P) := by
  apply Recovery.trace_identifies
  intro X
  rw [pairing,TraceDual.read,TraceDual.read,pairing,at_test,pull_turn]

def path (u : Z₀ ∈ unitary _) (L : Generator μ) (P : Op (μ × κ)) (t : ℝ) :=
  Triple.turn (Recovery.map_unitary (leftOp μ κ) u) (motion (amplify L κ) P t)

lemma moves (u : Z₀ ∈ unitary _) (L : Generator μ) (P : Op (μ × κ)) (t : ℝ) :
    HasDerivAt (path u L P)
      (dual (amplify (move u L) κ) (path u L P t)) t := by
  have h := Turn.linear (TraceDual.derivative (amplify L κ) P t)
    (embedding (Triple.turn (Recovery.map_unitary (leftOp μ κ) u)))
  simp only [embedding_apply] at h
  have k : amplify (move u L) κ = move (Recovery.map_unitary (leftOp μ κ) u) (amplify L κ) :=
    ContinuousLinearMap.ext (amplified u L)
  rw [k, path,←move_dual]
  exact h


end Gibbs.Rotated
