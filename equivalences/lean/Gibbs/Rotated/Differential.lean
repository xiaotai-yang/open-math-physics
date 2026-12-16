import Gibbs.Rotated.Total

/-! # The entropy differential inequality relative to the unchanged Gibbs target -/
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
open Set Filter
open scoped Topology
variable {cost₀ : ℝ} {t₁ : Transit.Data S}

abbrev Run (H : Sample d) (Ω : State (Block H × κ)) (Ξ : ℝ → State (Block H × κ)) :=
  Decay.Run (amplify (Synthesis.sampler H) κ) Ω Ξ

def entropy (H : Sample d) {W : Op (Block H)} (w : W ∈ unitary _) (σ : State κ) (Ω : State (Block H × κ)) (t : ℝ) :=
  Transit.entropy H σ (path w (Synthesis.sampler H) Ω.mat t)

lemma read (g : Run H Ω₀ Ξ) (w : W ∈ unitary _) (o : σ.Faithful)
    (r : 0 ≤ t) (j : (Lift.physical (Turn.rotate w (Ξ t))).Faithful) :
    entropy H w σ Ω₀ t = Turn.value H σ (Turn.rotate w (Ξ t)) := by
  rw [entropy,path,TraceDual.run g r,←Turn.rotate_mat w,Transit.actual j o]
  rfl

theorem differential [Nonempty κ] (u : Scatter.Estimate S b a c) (k : H ∈ F)
    (w : W ∈ unitary _) (l : Scatter.Local H w p q b) (h : Expense.Controls H L S.L S.A S.c)
    (y : Scatter.Idle H I) (g : Run H Ω₀ Ξ) (o : σ.Faithful)
    (r : 0 ≤ t) (j : (Lift.physical (Turn.rotate w (Ξ t))).Faithful)
    (x : Scatter.Exposed H I (Lift.physical (Turn.rotate w (Ξ t))) σ) :
    ∃ m, HasDerivAt (entropy H w σ Ω₀) m t ∧
      entropy H w σ Ω₀ t ≤ a * (-m) + c * Grow.energy L (Turn.rotate w (Ξ t)) := by
  obtain ⟨P,z⟩ := Lift.purify (Turn.rotate w (Ξ t))
  have v : path w (Synthesis.sampler H) Ω₀.mat t = (Turn.rotate w (Ξ t)).mat := by
    rw [path,TraceDual.run g r,Turn.rotate_mat]
  have e := moves w (Synthesis.sampler H) Ω₀.mat t
  rw [v] at e
  refine ⟨_,Turn.derivative o j v e,?_⟩
  rw [read g w o r j,total w o j z]
  exact u k w l h y x j z


end Gibbs.Rotated
