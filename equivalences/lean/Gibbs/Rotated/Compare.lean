import Gibbs.Rotated.Exchange

/-! # Combining both endpoint comparisons and the entropy decrease -/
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

def Observes (u : Exchange H p q a b r time) (Ξ : ℝ → State (Block H × κ)) (σ : State κ) :=
  ∀ t ∈ Icc (0:ℝ) 1, Scatter.Exposed H u.I (Lift.physical (Turn.rotate u.unit (Ξ t))) σ

theorem compare (l : Transit.Data S) (k : H ∈ F)
    (u : Exchange H p q a b r time)
    (A₀ : 0 ≤ C) (b₀ : 0 ≤ K) (θ₀ : 0 ≤ θ)
    (coord : Turn.Comparison S time a r C) (drop : Drop S b r θ K)
    (j : ρ.Faithful) (o : σ.Faithful) (m : ρ.Marginal σ)
    (y : Transit.Run H ρ Ξ) (x : Observes u Ξ σ) :
    Bridge.constant l θ C K * ρ.entropy (H.target.prod σ) ≤ Weighted.production H σ ρ := by
  letI := σ.has_index
  obtain ⟨L,c⟩ := S.controls H k
  have n (t) (h : t ∈ Icc (0:ℝ) 1) : (Lift.physical (Ξ t)).Marginal σ :=
    ((Synthesis.doubled H).reproduces (y.map t h.1)).marginal H.unital m
  have f := n 0 ⟨le_rfl,zero_le_one⟩
  rw [y.start] at f
  have g := (abs_le.mp (coord k u.unit u.route c f)).2
  have z := coord k u.unit u.route c (n 1 ⟨zero_le_one,le_rfl⟩)
  have i : Turn.value H σ (Lift.initial ρ) = ρ.entropy (H.target.prod σ) :=
    State.entropy_congr (Lift.original ρ) rfl
  rw [i] at g
  rw [abs_sub_comm] at z
  exact Bridge.pointwise l k c j o y θ₀ A₀ b₀ g (abs_le.mp z).2
    (drop k u.unit u.locality (terminal u.route u.unit) c u.idle y n x)


end Gibbs.Rotated
