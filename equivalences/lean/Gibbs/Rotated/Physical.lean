import Gibbs.Rotated.Dual

/-! # Test the conjugated lifted generator on the row algebra -/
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

open Synthesis
variable {W₀ : Op (ι × ι)}

abbrev place (u : W₀ ∈ unitary _) (κ ν : Type)
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :=
  (Flux.place ι κ ν).comp (Triple.turn u)

abbrev view (u : W₀ ∈ unitary _) (κ ν : Type)
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :=
  (Lift.view ι κ ν).comp (Triple.turn (Recovery.map_unitary (leftOp _ κ) u))

lemma double_test (u : W₀ ∈ unitary _) (κ ν : Type)
    [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] :
    (view u κ ν).comp (leftOp _ κ) = place u κ ν := by
  apply StarAlgHom.ext
  intro A
  simp only [view,place,StarAlgHom.comp_apply]
  rw [Triple.turn_embed _ u,Lift.double_test,Triple.turn_apply]

lemma physical (u : W₀ ∈ unitary _) (F : Energy ι) (P : Op ι)
    (ν : Type) [Fintype ν] [DecidableEq ν] (X : Op (ι × κ)) :
    Flux.change (Flux.jump F P (place u κ ν)) (place u κ ν (driftOp F P))
      (leftOp (ι × κ) (ι × ν) X) =
      Lift.view ι κ ν (Turn.watch (move u (lifted F P)) κ X) := by
  let y := Recovery.map_unitary (leftOp _ κ) u
  have h := Flux.in_memory F P (view u κ ν) (Triple.pull y (channel ι κ X))
  have d := DFunLike.congr_fun (double_test u κ ν) (driftOp F P)
  rw [StarAlgHom.comp_apply] at d
  rw [double_test,d] at h
  simp only [view,StarAlgHom.comp_apply,Triple.turn_pull,channel,Lift.row_test] at h
  rw [Turn.watch_at,amplified,at_test]
  exact h


end Gibbs.Rotated
