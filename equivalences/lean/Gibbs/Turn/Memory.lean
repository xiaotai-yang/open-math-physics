import Gibbs.Turn.Endpoint

/-! # A rotation on doubled spins leaves every memory test unchanged -/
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
variable {Z₀ : ℝ → Op μ} {U₀ : ℝ → Op (Block H)} {time : ℝ}
open Filter Set
open scoped Topology
variable {T₀ : State κ}

lemma memory (l : V ∈ unitary _) (P : State (μ × κ)) (A : Op κ) :
    (rotate l P).mean ((1 : Op μ) ⊗ₖ A) = P.mean ((1 : Op μ) ⊗ₖ A) := by
  have h : Vᴴ * V = 1 := l.1
  rw [rotate,Patch.state_mean,left_test,conjTranspose_kronecker,conjTranspose_one,
    ← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_one,h]

lemma margin (e : W ∈ unitary _) (i : (Lift.physical R).Marginal σ) :
    (Lift.physical (rotate e R)).Marginal σ := by
  intro A
  rw [←i,Lift.physical,Lift.physical,State.onAlgebra_mean,State.onAlgebra_mean,
    extend_tensor,map_one,memory]

lemma reference_row (H : Sample d) (T : State κ) (X : Op (H.Space × κ)) :
    ((reference H).prod T).mean (channel H.Space κ X) = (H.target.prod T).mean X := by
  induction X using Remote.tensor_induction with
  | zero => simp
  | add X Y h k => rw [map_add,State.mean_add,State.mean_add,h,k]
  | tensor X Y =>
    rw [channel,extend_tensor,State.prod_mean,State.prod_mean,reference,purification_left]

lemma after_rotation (h : Triple.turn e (reference H).mat = (reference H).mat)
    (T : State κ) (X : Op (H.Space × κ)) :
    (rotate e ((reference H).prod T)).mean (channel H.Space κ X) = (H.target.prod T).mean X := by
  rw [← reference_row H,State.mean,State.mean,rotate_prod,h,State.prod_mat]


end Gibbs.Turn
