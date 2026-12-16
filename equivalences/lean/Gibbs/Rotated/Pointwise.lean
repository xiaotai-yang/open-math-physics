import Gibbs.Rotated.Compare

/-! # A volume and memory independent rate for exposed input states -/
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
variable {time θ : ℝ}

theorem pointwise (h : Qualitative F) (v : Regular F) (i : step d ≤ p+p)
    (s : step d ≤ q) (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (r₀ : 0 ≤ r) (t₀ : 0 ≤ time) :
    ∃ α > 0, ∀ {H : Sample d}, H ∈ F → ∀ (u : Exchange H p q a b r time)
      {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : State (H.Space × κ)} {σ : State κ}
      {Ξ : ℝ → State (Block H × κ)}, ρ.Faithful → σ.Faithful → ρ.Marginal σ →
      Transit.Run H ρ Ξ → Observes u Ξ σ →
      α * ρ.entropy (H.target.prod σ) ≤ Weighted.production H σ ρ := by
  obtain ⟨S⟩ := FirstOrder.uniform h v q i
  obtain ⟨l⟩ := Transit.exists_data S v s
  obtain ⟨A,g,coord⟩ := Turn.uniform S s a₀ r₀ t₀
  obtain ⟨θ,B,o,z,w,drop⟩ := uniform l h v s b₀ r₀
  refine ⟨Bridge.constant l θ A B,Bridge.constant_pos l o.le z g w,?_⟩
  intro H k u κ _ _ ρ σ Ξ j e m y x
  exact compare l k u g w o.le coord drop j e m y x


end Gibbs.Rotated
