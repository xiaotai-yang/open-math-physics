import Gibbs.BlockFlow.Bound

/-! # Collect differentiable scalar upper bounds over a finite set -/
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

def AtMost (f : ℝ → ℝ) (t a : ℝ) := ∃ v, HasDerivAt f v t ∧ v ≤ a

lemma AtMost.trans {f : ℝ → ℝ} (h : AtMost f t a) (v : a ≤ b) :
    AtMost f t b :=
  let ⟨x,j,k⟩ := h
  ⟨x,j,k.trans v⟩

lemma collect {α : Type} (s : Finset α) (f : α → ℝ → ℝ) (b : α → ℝ)
    (l : ∀ i ∈ s, AtMost (f i) t (b i)) :
    AtMost (fun v => ∑ i ∈ s, f i v) t (∑ i ∈ s, b i) := by
  have h (i) (j : i ∈ s) : HasDerivAt (f i) (deriv (f i) t) t :=
    (l i j).choose_spec.1.differentiableAt.hasDerivAt
  refine ⟨_,HasDerivAt.fun_sum h,sum_le_sum fun i j => ?_⟩
  exact (l i j).choose_spec.1.deriv.trans_le (l i j).choose_spec.2

abbrev path (H : Sample d) (M : Op (Block H × κ)) :=
  TraceDual.motion (amplify (Synthesis.sampler H) κ) M

abbrev row (H : Sample d) (M : Op (Block H × κ)) :=
  block κ 1 1 M

abbrev expanded (B : Binning.Bins r δ) (H : Sample d) (M : Op (Block H × κ)) (i : H.sites) :=
  row H M + pad B H M i

abbrev flowMap (H : Sample d) (κ : Type) [Fintype κ] [DecidableEq κ] :=
  dual (amplify H.sampler κ)


end Gibbs.Transit
