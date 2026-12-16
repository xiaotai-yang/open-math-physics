import Gibbs.Scatter.Limit

/-! # Choose the cells after the logarithmic exponents and before the sample -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Scatter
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
variable {m : ℕ} {prices₀ : Prices H f g V Y X₀ N₀ m s}
open Information
variable {I : Finset H.sites} {ρ₀ : State (H.Space × κ)} {P₁ : Op (H.Space × κ)}
  {P₂ : Op (H.Space × ν)} {j₀ : Option Axis}
variable {f₁ : Op H.Space →⋆ₐ[ℂ] Op (H.Space × κ)}
  {g₁ : Op H.Space →⋆ₐ[ℂ] Op (H.Space × ν)}
  {p₀ : unitVec (vec P)}

abbrev demand (d p q : ℕ) := depth d (index d p q) (power p q)

structure Local (H : Sample d) {W : Op (Block H)} (e : W ∈ unitary _)
    (p q : ℕ) (b : ℝ) : Prop where
  jump : Localizes H (Triple.turn e) (Skew.demand d p q) b
  coefficient : Localizes H (Triple.turn e) (index d p q) b
  reverse : Localizes H (Triple.pull e) (demand d p q) b

def Estimate (S : Setup F p q) (b a c : ℝ) :=
  ∀ {H : Sample d}, H ∈ F → ∀ {W : Op (Block H)} (e : W ∈ unitary _), Local H e p q b →
    ∀ {L : H.sites → Op (Block H)}, Expense.Controls H L S.L S.A S.c →
      ∀ {I : Finset H.sites}, Idle H I →
      ∀ {κ ν : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype ν]
        [DecidableEq ν] [Nonempty ν] {R : State (Block H × κ)} {σ : State κ}
        {P : Matrix (H.Space × κ) (H.Space × ν) ℂ}, Exposed H I (Lift.physical R) σ →
          (Lift.physical R).Faithful → Lift.Amplitude R P →
            Turn.value H σ R ≤ a * output H (rowMap H κ) (rowMap H ν) (Triple.turn e) P +
              c * Grow.energy L R

theorem uniform (S : Setup F p q) (h : Qualitative F) (v : Regular F) (s : step d ≤ q)
    (y : 0 ≤ b) : ∃ a c, 0 < a ∧ 0 ≤ c ∧ Estimate S b a c := by
  obtain ⟨w⟩ := Weighted.uniform S v s
  obtain ⟨r,δ,z,k,B,_,_,t⟩ :=
    Direction.uniform h v (index d p q) (power p q + step d)
  refine ⟨multiple S B (b*k*b),cost w B b (b*k*b),multiple_pos _ _ _,cost_nn _ _ _ y,?_⟩
  intro H l W e n L m I i κ ν _ _ _ _ _ _ R σ P f u g
  exact limit w l m n.jump (resolves e n.coefficient n.reverse (t H l).2) i f u g


end Gibbs.Scatter
