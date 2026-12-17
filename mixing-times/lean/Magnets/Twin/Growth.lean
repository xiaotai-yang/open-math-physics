import Magnets.Twin.Swap
import Mathlib.Analysis.ODE.Gronwall

/-! # Imaginary-time norm growth controlled by a boundary perturbation

We only differentiate along a real segment. Its derivative factors
through the imaginary translate of the difference across the cut.
-/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Twin
open Magnets.Wave Gibbs.Double
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable [DecidableEq ι] {K : Energy ι} {P Q : Op ι}

lemma slide_lin (D : Energy μ) (s : ℝ) (z : ℂ) (A : Op μ) :
    D.slide s (z • A) = z • D.slide s A := by
  rw [Energy.slide,Matrix.mul_smul,Matrix.smul_mul];rfl

omit [Fintype μ] [DecidableEq μ] in
lemma smul_real (s : ℝ) (A : Op μ) : s • A = (s:ℂ) • A := by
  ext i j : 1
  exact (Complex.coe_smul _ _).symm

lemma slide_diff (D : Energy μ) (A : Op μ) (t : ℝ) :
    HasDerivAt (fun u => D.slide u A) (D.slide t (brack D.mat A)) t := by
  rw [← D.pieces A,map_sum]
  simp only [Energy.slide_sum,brack_apply,Energy.bracket_piece,slide_lin]
  simp only [Energy.slide,Energy.power_piece]
  apply HasDerivAt.fun_sum
  intro i _
  have h := @HasDerivAt.smul_const ℝ _ (Op μ) _ _ t ℂ _ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ _) _ _
    ((((hasDerivAt_id' t).mul_const (D.freq i)).exp).ofReal_comp) (D.piece i A)
  simpa only [one_mul,Complex.ofReal_mul,smul_smul,mul_comm (D.freq i : ℂ)] using h

lemma growth (f : ‖A‖ ≤ 1) (e : brack D.mat A = B*A) (r : |s| ≤ 1)
    (u : ∀ t, |t| ≤ |s| → ‖D.slide t B‖ ≤ b) :
    ‖D.slide s A‖ ≤ exp b := by
  let W := fun t : ℝ => D.slide (t*s) A
  let F := fun t : ℝ => s • (D.slide (t*s) B * W t)
  have j (t : ℝ) : HasDerivAt W (F t) t := by
    have k := (slide_diff D A (t*s)).scomp t ((hasDerivAt_id' t).mul_const s)
    rw [one_mul,e,slide_prod] at k
    exact k
  have z : ‖W 0‖ ≤ 1 := by
    dsimp only [W]
    rwa [zero_mul,Energy.slide,neg_zero,Energy.power_zero,mul_one,one_mul]
  have l (t) (v : t ∈ Set.Ico (0:ℝ) 1) : ‖F t‖ ≤ b * ‖W t‖ + 0 := by
    have k := u (t*s) (by rw [abs_mul,abs_of_nonneg v.1];exact
      mul_le_of_le_one_left (abs_nonneg _) v.2.le)
    rw [add_zero]
    unfold F
    rw [smul_real s,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) r).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right k (norm_nonneg _)))
  have k := norm_le_gronwallBound_of_norm_deriv_right_le
    (show ContinuousOn W (Set.Icc (0:ℝ) 1) from fun t _ =>
      (j t).continuousAt.continuousWithinAt)
    (fun t _ => (j t).hasDerivWithinAt) z l 1 ⟨zero_le_one,le_rfl⟩
  simpa only [W,one_mul,gronwallBound_ε0,sub_zero,mul_one] using k

end Magnets.Twin
