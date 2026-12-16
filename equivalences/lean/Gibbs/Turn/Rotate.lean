import Gibbs.Turn.Speed

/-! # Rotating a doubled state without acting on the memory -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Turn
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
variable {K₀ : Generator (Block H)} {curve : ℝ → Op (Block H × κ)} {V₀ : H.sites → Op (Block H)}
open Rotation
variable {W : Op (Block H)} {e : W ∈ unitary _} {ξ : State (Block H)}
  {η : State (Block H × κ)} {Q : Op μ} {V : Op μ} {P₀ : State (μ × κ)}

def rotate {V : Op μ} (l : V ∈ unitary _) (P : State (μ × κ)) : State (μ × κ) :=
  P.conjBy (Recovery.map_unitary (leftOp μ κ) l)

lemma rotate_mat (l : V ∈ unitary _) (P : State (μ × κ)) :
    (rotate l P).mat = Triple.turn (Recovery.map_unitary (leftOp μ κ) l) P.mat := by
  exact State.eval_conjBy (ρ:=P) (Recovery.map_unitary (leftOp μ κ) l) id

lemma read (l : V ∈ unitary _) (P : State (μ × κ)) (B : Op μ) :
    (rotate l P).mean (leftOp μ κ B) = (P.onAlgebra (leftOp μ κ)).mean (Triple.pull l B) := by
  rw [rotate,Patch.state_mean,State.onAlgebra_mean,Triple.pull_apply,
    back,map_mul,map_mul,embed_star]

lemma read_energy (e : W ∈ unitary _) (R : State (Block H × κ)) (L : H.sites → Op (Block H)) :
    Grow.energy L (rotate e R) =
      wt (R.onAlgebra (leftOp (Block H) κ)) (Triple.pull e (Grow.meter L)) := by
  rw [Grow.energy,wt,read,wt]

lemma rotate_prod (l : V ∈ unitary _) (P : State μ) (T : State κ) :
    (rotate l (P.prod T)).mat = Triple.turn l P.mat ⊗ₖ T.mat := by
  rw [rotate_mat,State.prod_mat,Triple.turn_apply,Triple.turn_apply,act,act,left_test,
    conjTranspose_kronecker,conjTranspose_one,←mul_kronecker_mul,←mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one]


end Gibbs.Turn
