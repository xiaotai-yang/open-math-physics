import Gibbs.Scatter.Uniform

/-! # Conjugation commutes with adjoining an idle register -/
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

def move (u : Z₀ ∈ unitary _) (L : Generator μ) : Generator μ :=
  (embedding (Triple.turn u)).comp (L.comp (embedding (Triple.pull u)))

lemma at_test (u : Z₀ ∈ unitary _) (L : Generator μ) (A : Op μ) :
    move u L A = Triple.turn u (L (Triple.pull u A)) := rfl

lemma move_one (u : Z₀ ∈ unitary _) {L : Generator μ} (v : L 1 = 0) :
    move u L 1 = 0 := by rw [at_test,map_one,v,map_zero]

lemma left_turn (u : Z₀ ∈ unitary _) (A : Op μ) (T : Op κ) :
    Triple.turn (Recovery.map_unitary (leftOp μ κ) u) (A ⊗ₖ T) =
      Triple.turn u A ⊗ₖ T := by
  rw [turn_apply,turn_apply,act,act,left_test,conjTranspose_kronecker,conjTranspose_one,
    ←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

lemma left_pull (u : Z₀ ∈ unitary _) (A : Op μ) (T : Op κ) :
    Triple.pull (Recovery.map_unitary (leftOp μ κ) u) (A ⊗ₖ T) =
      Triple.pull u A ⊗ₖ T := by
  rw [pull_apply,pull_apply,back,back,left_test,conjTranspose_kronecker,conjTranspose_one,
    ←mul_kronecker_mul,←mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

lemma amplified (u : Z₀ ∈ unitary _) (L : Generator μ) (X : Op (μ × κ)) :
    amplify (move u L) κ X =
      move (Recovery.map_unitary (leftOp μ κ) u) (amplify L κ) X := by
  induction X using Remote.tensor_induction with
  | zero => simp
  | add X Y h k => rw [map_add,map_add,h,k]
  | tensor A T => rw [amplify_tensor,at_test,at_test,left_pull,amplify_tensor,left_turn]


end Gibbs.Rotated
