import Gibbs.Bridge.Pointwise

/-! # Uniform complete MLSI conditional on the change of coordinates and product estimate -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Bridge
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

variable {Ξ : ℝ → State (Block H × κ)} {l : Transit.Data S} {a₀ a₁ F₀ F₁ X₀ X₁ E₀ E₁ I₀ θ : ℝ}

theorem complete (S : Setup F p q) (v : Regular F) (s : step d ≤ q)
    (u : 0 ≤ θ) (z : θ < 1) (f : 0 ≤ a) (h : 0 ≤ b)
    (w : ∀ H ∈ F, ∃ L, Expense.Controls H L S.L S.A S.c ∧ Compares H L a b θ) :
    CompleteMLSI F := by
  obtain ⟨l⟩ := Transit.exists_data S v s
  refine ⟨constant l θ a b,constant_pos l u z f h,?_⟩
  intro H k
  obtain ⟨L,c,t⟩ := w H k
  apply Decay.complete
  intro n σ ρ o j m
  letI := σ.has_index
  obtain ⟨Ξ,y⟩ := (Synthesis.doubled H).run (Lift.initial ρ)
  obtain ⟨x₀,x₁,g,i,r⟩ := t j o m y
  exact pointwise l k c j o y u f h g i r


end Gibbs.Bridge
