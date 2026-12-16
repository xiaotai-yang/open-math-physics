import Gibbs.Radical.Transport
import Gibbs.Entropy.Pinching

/-! # Averaging over a reflection supplies the commuting reference -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
lemma half (x : X.IsHermitian) (h : Push (pinch X) ρ σ) : Half ρ σ := by
  intro Y
  rw [pinch_blend x] at h
  have b := (Complex.nonneg_iff.mp
    (ρ.mean_nonneg ((posSemidef_self_mul_conjTranspose Y).conjTranspose_mul_mul_same X))).1
  rw [h,blend_apply,State.mean_add,State.mean_smul,ContinuousLinearMap.one_apply,
    State.mean_smul,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,conjugation_apply]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) b)

lemma Half.faithful (h : Half ρ σ) (u : ρ.Faithful) : σ.Faithful := by
  apply Pieces.criterion
  intro Y y
  have w := h Yᴴ
  rw [conjTranspose_conjTranspose,y,Complex.zero_re] at w
  have v := Complex.nonneg_iff.mp (ρ.mean_nonneg (posSemidef_conjTranspose_mul_self Y))
  exact Recovery.mean_square_zero u (Complex.ext (by simp only [Complex.zero_re];linarith [v.1]) v.2.symm)

lemma pinch_adjoint (X A Y : Op μ) :
    trace (pinch X A * Y) = trace (A * pinch X Y) := by
  rw [pinch_apply,pinch_apply,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,
    Matrix.add_mul,Matrix.mul_add,trace_add,trace_add,trace_mul_cycle' A]
  simp only [Matrix.mul_assoc]

section
local instance : CStarAlgebra (Op μ) where

lemma commutes (x : X.IsHermitian) (q : X*X = 1) (h : Push (pinch X) ρ σ) :
    Commute X (root σ.mat) := by
  have a : pinch X σ.mat = σ.mat := by
    apply Recovery.trace_identifies
    intro A
    rw [pinch_adjoint]
    exact ((pinch_reset x q).fixed h A).symm
  have c : Commute σ.mat X := by simpa only [a] using commute_pinched q σ.mat
  apply Commute.symm
  unfold root
  erw [CFC.sqrt_eq_cfc (a := σ.mat)]
  exact c.cfc_nnreal _

end

lemma restrict (f : Op κ →⋆ₐ[ℂ] Op μ) {U : Op κ} (h : Push (pinch (f U)) ρ σ) :
    Push (pinch U) (ρ.onAlgebra f) (σ.onAlgebra f) := by
  intro Y
  rw [State.onAlgebra_mean,State.onAlgebra_mean,h,pinch_apply,pinch_apply,map_smul,
    map_add,map_mul,map_mul]

end Gibbs.Radical
