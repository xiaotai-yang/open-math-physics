import Gibbs.Transit.Loss

/-! # Uniform physical loss for every finite memory and every time -/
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

lemma same {A B T U : State μ} {L : Generator μ} (e : Evolves L t T A)
    (f : Evolves L t T B) (h : A.Faithful) (k : B.Faithful) (g : U.Faithful) :
    A.entropy U = B.entropy U := by
  have l : A.mat = B.mat := by
    apply Recovery.trace_identifies
    intro X
    exact (e X).trans (f X).symm
  rw [←Ensemble.reference (Flux.faithful h) (Flux.faithful g),
    ←Ensemble.reference (Flux.faithful k) (Flux.faithful g),l]

theorem Data.physical [Nonempty κ] (l : Data S) (k : H ∈ F)
    (j : ρ.Faithful) (o : σ.Faithful) {T : State (H.Space × κ)}
    (b : 0 ≤ t) (y : Evolves (amplify H.sampler κ) t ρ T) :
    ρ.entropy (H.target.prod σ) - T.entropy (H.target.prod σ) ≤
      l.coefficient t * Weighted.production H σ ρ := by
  obtain ⟨L,c⟩ := S.controls H k
  obtain ⟨Ξ,m⟩ := (Synthesis.doubled H).run (Lift.initial ρ)
  have h := faithful ((CommonFlow.sampler H.energy (onsite H.sites)).positive b) y j
  rw [same y ((Synthesis.doubled H).reproduces (m.map t b)) h (positive j m b)
    (H.target.prod_faithful σ H.faithful o)]
  exact l.loss k c j o m b

theorem uniform (h : Qualitative F) (v : Regular F) :
    ∃ C : ℝ → ℝ, (∀ t, 0 < C t) ∧
    ∀ {H : Sample d}, H ∈ F → ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
      {ρ T : State (H.Space × κ)} {σ : State κ}, ρ.Faithful → σ.Faithful →
      ∀ {t : ℝ}, 0 ≤ t → Evolves (amplify H.sampler κ) t ρ T →
        ρ.entropy (H.target.prod σ) - T.entropy (H.target.prod σ) ≤
          C t * Production.rate (amplify H.sampler κ) (H.target.prod σ) ρ := by
  obtain ⟨S⟩ := FirstOrder.uniform h v (step d) (Nat.le_add_right (step d) (step d))
  obtain ⟨l⟩ := exists_data S v le_rfl
  refine ⟨l.coefficient,l.coefficient_pos,?_⟩
  intro H k κ _ _ ρ T σ j o t b y
  letI := σ.has_index
  exact l.physical k j o b y


end Gibbs.Transit
