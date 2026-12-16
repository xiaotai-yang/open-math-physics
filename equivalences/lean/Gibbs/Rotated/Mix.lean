import Gibbs.Rotated.Faithful

/-! # Exposure and faithfulness for exactly the same mixture -/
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

lemma mixture (A : State μ) (T σ : State κ) (j : δ ∈ Icc (0:ℝ) 1) :
    (A.prod (Decay.mix T σ δ)).Mixture δ (A.prod T) (A.prod σ) := by
  intro X
  induction X using Remote.tensor_induction with
  | zero => simp
  | add X Y h k => rw [State.mean_add,h,k,State.mean_add,State.mean_add];ring
  | tensor X Y => rw [State.prod_mean,State.prod_mean,State.prod_mean,Decay.is_mix T σ j Y];ring

lemma exposed (m : Turn.Preserves H w (Turn.level d) r)
    (T : State κ) (g : δ ∈ Icc (0:ℝ) 1)
    (x : Scatter.Exposed H I (Lift.physical (Turn.rotate w R)) σ) :
    Scatter.Exposed H I
      (Lift.physical (Turn.rotate w (Turn.regularize H T R δ))) (Decay.mix T σ δ) := by
  intro X t
  rw [mixture H.target T σ g X,Turn.rotated_mix m.fixed g X,x X t]

lemma positive (m : Turn.Preserves H w (Turn.level d) r)
    (t : T₀.Faithful) (g : δ ∈ Ioc (0:ℝ) 1) (R : State (Block H × κ)) :
    (Lift.physical (Turn.rotate w (Turn.regularize H T₀ R δ))).Faithful :=
  Decay.faithful_of_mix (Turn.rotated_mix m.fixed ⟨g.1.le,g.2⟩)
    (H.target.prod_faithful _ H.faithful t) g.1 g.2


end Gibbs.Rotated
