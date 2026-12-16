import Gibbs.Rotated.Mix

/-! # The regularized endpoint energies converge to the correct entropies -/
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

lemma regular_run (g : Run H Ω₀ Ξ) (T : State κ) (z : δ ∈ Icc (0:ℝ) 1) :
    Run H (Turn.regularize H T Ω₀ δ) (fun t => Turn.regularize H T (Ξ t) δ) :=
  Decay.mix_run g (Decay.station_mem (Synthesis.doubled H).fixes T) z

lemma endpoint (m : Turn.Preserves H w (Turn.level d) r)
    (f : T₀.Faithful) (g : Run H Ω₀ Ξ) (p : 0 ≤ t)
    (j : (Lift.physical (Ξ t)).Marginal σ) :
    Tendsto (fun δ => entropy H w (Decay.mix T₀ σ δ) (Turn.regularize H T₀ Ω₀ δ) t)
      (𝓝[>] 0) (𝓝 (Turn.value H σ (Turn.rotate w (Ξ t)))) := by
  refine (Decay.limit_mix H.energy T₀ (Turn.margin w j)).congr' ?_
  filter_upwards [Decay.small_pos] with δ h
  have z : δ ∈ Icc (0:ℝ) 1 := ⟨h.1.le,h.2⟩
  rw [entropy,path,TraceDual.run (regular_run g T₀ z) p,←Turn.rotate_mat w]
  exact (Turn.entropy_mix f (Decay.mix_faithful f σ h) h
    (Turn.rotated_mix m.fixed z)).symm

lemma errors (T : State κ) (c : Expense.Controls H L S.L S.A S.c) (K : ℝ)
    (Ω : State (Block H × κ)) :
    Tendsto (fun δ => K * Grow.energy L (Turn.regularize H T Ω δ))
      (𝓝[>] 0) (𝓝 (K * Grow.energy L Ω)) := by
  have i : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub i).mul_const (Grow.energy L Ω)).const_mul K
  simp only [sub_zero,one_mul] at h
  apply h.congr'
  filter_upwards [Decay.small_pos] with δ p
  exact congrArg (K*·) (Turn.energy_mix c ⟨p.1.le,p.2⟩ T Ω).symm


end Gibbs.Rotated
