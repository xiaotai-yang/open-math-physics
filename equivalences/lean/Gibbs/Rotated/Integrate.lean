import Gibbs.Rotated.Differential

/-! # Solve the affine scalar inequality on one time interval -/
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

def theta (a : ℝ) := Real.exp (-a⁻¹*1)

lemma theta_pos (a : ℝ) : 0 < theta a := Real.exp_pos _

lemma theta_lt (h : 0 < a) : theta a < 1 := by
  rw [theta,mul_one,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (inv_pos.mpr h)

lemma integrate {f : ℝ → ℝ} (v : 0 < a)
    (k : ∀ t ∈ Icc (0:ℝ) 1, ∃ m, HasDerivAt f m t ∧ f t ≤ a * (-m) + C) :
    f 1 ≤ theta a * f 0 + (1-theta a) * C := by
  let g := fun t ↦ f t - C
  have h (s : ℝ) (p : s ∈ Icc (0:ℝ) 1) : ∃ m, HasDerivAt g m s ∧ a⁻¹ * g s ≤ -m := by
    obtain ⟨m,q,l⟩ := k s p
    exact ⟨m,q.sub_const C,(inv_mul_le_iff₀ v).mpr (sub_le_iff_le_add.mpr l)⟩
  have w : ContinuousOn g (Icc 0 1) := by
    intro s p
    obtain ⟨_,b,_⟩ := h s p
    exact b.continuousAt.continuousWithinAt
  have t : g 1 ≤ theta a * g 0 := by
    apply Decay.integrating zero_le_one w
    intro s p
    obtain ⟨m,b,o⟩ := h s ⟨p.1.le,p.2⟩
    exact ⟨g,m,b,o,rfl,fun _ _ => le_rfl⟩
  unfold g at t
  linarith only [t]


end Gibbs.Rotated
