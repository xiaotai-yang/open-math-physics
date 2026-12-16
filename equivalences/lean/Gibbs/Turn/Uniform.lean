import Gibbs.Turn.AllRanks

/-! # Uniform entropy comparison for every localized reference-preserving exchange -/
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

def Comparison (S : Setup F p q) (time a r A : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ {W : Op (Block H)} (e : W ∈ unitary _),
    Route H p q a r time W →
    ∀ {L : H.sites → Op (Block H)}, Expense.Controls H L S.L S.A S.c →
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {R : State (Block H × κ)} {σ : State κ},
      (Lift.physical R).Marginal σ →
      |value H σ (rotate e R) - value H σ R| ≤ A * Grow.energy L R

theorem uniform (S : Setup F p q) (w : step d ≤ q) (a₀ : 0 ≤ a)
    (r₀ : 0 ≤ r) (t₀ : 0 ≤ time) : ∃ A ≥ 0, Comparison S time a r A := by
  obtain ⟨s,z,g⟩ := Grow.localized d (level d) S.positive S.decay
  obtain ⟨u,y,m⟩ := Contract.constant d (level d) S.positive S.decay
  obtain ⟨b⟩ := Skew.uniform S
  refine ⟨amount b a time (price d (s*r) u),?_,?_⟩
  · have := price_nn d (mul_nonneg z.le r₀) y.le
    have := cost_nn b
    unfold amount
    positivity
  intro H k W e l L c κ _ _ R σ o
  obtain ⟨U,T,f,j⟩ := c.prepared
  exact all_ranks l e b k w c o m z.le y.le (fun i ↦ g f (x:=i) (j i))


end Gibbs.Turn
