import Gibbs.MovingList.Uniform
import Gibbs.Smear.Uniform

/-! # The norm of a rectangular test depends only on a reduced state -/
noncomputable section
open Real Finset
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalError
open Alignment Double Detector CkgGap Register Purity Sandwich FinitePatch Weight CompactChange
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {Y Z : Matrix μ κ ℂ} {M : Op μ}
  {s t u v b c a C K J δ ε T r : ℝ} {d n p q k : ℕ} {F : Family d} {H : Sample d}
  {x y : Site d} {Λ : Region d} {G : Layout d} {A : Op (Block H)}
  {U : Reduction.Joint H G} {τ : State (G.V H.sites)} {σ : State (Block H)}
  {w₀ : Vacuum (plus G)} {f : Op H.Space →⋆ₐ[ℂ] Op μ} {g : Op H.Space →⋆ₐ[ℂ] Op κ}
  {B : Binning.Bins r δ} {b₀ : Site d → ℝ}

def restrict (e : Op ι →⋆ₐ[ℂ] Op (μ × κ)) (h : unitVec (vec Y)) :=
  (state (vec Y) h).onAlgebra e

lemma read (e : Op ι →⋆ₐ[ℂ] Op (μ × κ)) (h : unitVec (vec Y)) (A : Op ι) :
    (restrict e h).mean A = trace (Yᴴ * Shift.act (e A) Y) := by
  rw [restrict,State.onAlgebra_mean,(renders_state h).mean,←vec_inner Y,Shift.vec_act]

lemma test (e : Op ι →⋆ₐ[ℂ] Op (μ × κ)) (h : unitVec (vec Y)) (A : Op ι) :
    matHsNorm (Shift.act (e A) Y) = amp (restrict e h) A := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (nn _ _)).mp
  rw [amp_sq,Rotation.wt,restrict,State.onAlgebra_mean,(renders_state h).mean,map_mul,embed_star,
    matHsNorm_sq,matHsNormSq,matInner,←vec_inner,Shift.vec_act,conjTranspose_mul,Matrix.mul_assoc,
    Matrix.mul_assoc]

lemma apply_test (f : Op H.Space →⋆ₐ[ℂ] Op μ) (r : RealForm g)
    (A : Op H.Space) (Y : Matrix μ κ ℂ) :
    Shift.act (tensorOp f g (Binning.residualMap H.energy A)) Y =
      Gradient.test H.energy f g A Y := by
  change Shift.act (tensorOp f g (Parent.difference A (H.energy.slide (1/2) A))) Y = _
  rw [Parent.difference,map_sub,left_test,right_test,tensor_test,tensor_test,map_one,map_one,r,
    ←left_test,←right_test,Shift.act_sub,Shift.act_left,Shift.act_right]
  rfl

end Gibbs.LocalError
