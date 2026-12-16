import Gibbs.Scatter.Transfer

/-! # Resolve weighted displacements in the rotated rows -/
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
  {M₂ : H.sites → Op κ} {α β γ cost gain shift : ℝ} {b₀ : Site d → ℝ}
  {Z₀ : H.sites → ℝ} {A₀ : Op (μ × κ)}
variable {w₁ : Weighted.Constants S} {v₀ : H.sites × Axis → ℝ}
  {X₀ : H.sites → Op μ} {N₀ : H.sites → Op κ}
variable {m : ℕ} {prices₀ : Prices H f g V Y X₀ N₀ m s}
open Information

abbrev depth (d p m : ℕ) := p + Weight.need d p (m + step d)

def Resolves (B : Binning.Bins r δ) (H : Sample d)
    (V : Op (Block H) →⋆ₐ[ℂ] Op (Block H)) (p m : ℕ) (b : ℝ) :=
  ∀ (i : H.sites) {A : Op (Block H)} {a : ℝ},
    Tiny (Layout.data d) i.val (depth d p m) a A → A * (reference H).mat = 0 →
    ∃ L : Direction.Native H, (∀ (y : H.sites) j u, Tiny (Layout.data d) i.val p
      (a*b*Weight.w (m+step d) i.val y.val) (V (L y j u))) ∧ A = V (Direction.natural B H L)

lemma resolves (e : W ∈ unitary _)
    (l : Localizes H (Triple.turn e) p b)
    (t : Localizes H (Triple.pull e) (depth d p m) c)
    (g : Direction.Generates B H p (m+step d) C) :
    Resolves B H (Triple.turn e) p m (c*C*b) := by
  intro i A a y z
  obtain ⟨L,k,h⟩ := g i (t.localize y) (t.kills z)
  refine ⟨L,?_,?_⟩
  · intro x j u
    have w := l.localize (k x j u)
    rwa [mul_right_comm _ (Weight.w _ _ _),mul_assoc a c C,mul_assoc a] at w
  · rw [← h,Triple.turn_pull]


end Gibbs.Scatter
