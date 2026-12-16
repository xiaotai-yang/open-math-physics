import Gibbs.Turn.Rate

/-! # Amplify the commutator evolution and evaluate its physical row -/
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

def action (B : Op μ) : Generator μ :=
  (LinearMap.mulRight ℂ B - LinearMap.mulLeft ℂ B).toContinuousLinearMap

lemma action_at (A B : Op μ) : action A B = B * A - A * B := rfl

lemma action_one (A : Op μ) : action A 1 = 0 := by
  rw [action_at,one_mul,mul_one,sub_self]

lemma amplify_action (A : Op μ) (X : Op (μ × κ)) :
    amplify (action A) κ X = X * leftOp μ κ A - leftOp μ κ A * X := by
  induction X using Remote.tensor_induction with
  | zero => simp
  | add X Y h k => rw [map_add,h,k,add_mul,mul_add]; abel
  | tensor X Y =>
    rw [amplify_tensor,action_at,left_test,←mul_kronecker_mul,←mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
    ext i j : 1
    simp [sub_mul]

lemma read_action (A : Op (μ × μ)) (X : Op (μ × κ)) :
    Lift.view μ κ ν (watch (action A) κ X) =
      leftOp (μ × κ) (μ × ν) X * Flux.place μ κ ν A -
        Flux.place μ κ ν A * leftOp (μ × κ) (μ × ν) X := by
  rw [watch_at,amplify_action,map_sub,map_mul,map_mul,Lift.double_test,Lift.row_test]


end Gibbs.Turn
