import Gibbs.Rotated.Energy

/-! # Entropy contraction on a trajectory with faithful rotated rows -/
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

def error (a c K : ℝ) := (1-theta a) * (c*K)

lemma error_nn (x : 0 < a) (y : 0 ≤ c) (z : 0 ≤ K) : 0 ≤ error a c K :=
  mul_nonneg (sub_nonneg.mpr (theta_lt x).le) (mul_nonneg y z)

theorem faithful (u : Scatter.Estimate S b a c) (v : EnergyBound S r K)
    (a₀ : 0 < a) (c₀ : 0 ≤ c) (k : H ∈ F) (w : W ∈ unitary _)
    (l : Scatter.Local H w p q b) (m : Turn.Preserves H w (Turn.level d) r)
    (h : Expense.Controls H L S.L S.A S.c) (y : Scatter.Idle H I)
    (g : Run H Ω₀ Ξ) (o : σ.Faithful)
    (j : ∀ t ∈ Icc (0:ℝ) 1, (Lift.physical (Turn.rotate w (Ξ t))).Faithful)
    (x : ∀ t ∈ Icc (0:ℝ) 1, Scatter.Exposed H I (Lift.physical (Turn.rotate w (Ξ t))) σ) :
    entropy H w σ Ω₀ 1 ≤ theta a * entropy H w σ Ω₀ 0 + error a c K * Grow.energy L Ω₀ := by
  letI := σ.has_index
  have b₁ (t) (s : t ∈ Icc (0:ℝ) 1) :
      ∃ n, HasDerivAt (entropy H w σ Ω₀) n t ∧
        entropy H w σ Ω₀ t ≤ a * (-n) + c * (K * Grow.energy L Ω₀) := by
    obtain ⟨n,z,i⟩ := differential u k w l h y g o s.1 (j t s) (x t s)
    exact ⟨n,z,i.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (v k w m h g t s) c₀) _)⟩
  rw [error,mul_assoc (1-theta a),mul_assoc c]
  exact integrate a₀ b₁


end Gibbs.Rotated
