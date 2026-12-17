import Magnets.Wave.Column
import Gibbs.Rows.Budget

/-! # Product estimate for the thermal residual -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

def defect (D : Energy μ) (s : ℝ) (Y A : Op μ) := size D s (Rows.rowMap D Y) A

lemma defect_pos (D : Energy μ) (s : ℝ) (Y A : Op μ) :
    0 ≤ defect D s Y A := size_pos _ _ _ _

lemma slide_real (D : Energy μ) (s t : ℝ) (A : Op μ) :
    D.slide s (D.rotate t A) = D.rotate t (D.slide s A) := by
  have h := slide_move D A s 0 t
  rw [add_zero,move,move,Energy.slide,Energy.slide,neg_zero,Energy.power_zero,one_mul,mul_one] at h
  exact h

lemma defect_one (D : Energy μ) (s : ℝ) (Y : Op μ) :
    defect D s Y 1 ≤ 0 := by
  apply size_bound le_rfl
  intro t
  have h : D.rotate (4*s*t) 1 = 1 := by
    rw [Energy.rotor_action,mul_one]
    exact (D.rotor_unit _).2
  change matHsNorm (Regularization.row D _ _) ≤ _
  rw [h,Regularization.row,Rows.slide_one,one_mul,mul_one,sub_self,←flat_norm,
    show flat (0:Op μ) = 0 from rfl,norm_zero]

lemma defect_mul (D : Energy μ) (s : ℝ) (Y A B : Op μ) :
    defect D s Y (A*B) ≤ ‖A‖ * defect D s Y B + ‖D.slide (1/2) B‖ * defect D s Y A := by
  unfold defect size
  rw [← rms_scale (norm_nonneg _),← rms_scale (norm_nonneg _)]
  apply rms_sum (orbit_good _ _ _ _) ((orbit_good _ _ _ _).scale _)
    ((orbit_good _ _ _ _).scale _) (fun _ => matHsNorm_nonneg _)
  intro t
  let u := 4*s*t
  change matHsNorm (Regularization.row D (D.rotate u (A*B)) Y) ≤ _
  rw [rotate_prod,row_prod,slide_real, mul_comm (‖D.slide _ _‖)]
  exact (hs_add _ _).trans (add_le_add
    ((matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
      (mul_le_mul_of_nonneg_right (D.rotate_norm _ _) (matHsNorm_nonneg _)))
    ((matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (D.rotate_norm _ _) (matHsNorm_nonneg _))))

lemma row_error (D : Energy μ) (A : Op μ) (e : matHsNorm Y = 1) :
    matHsNorm (Rows.rowMap D Y A) ≤ ‖A‖ + ‖D.slide (1/2) A‖ := by
  apply (hs_sub _ _).trans
  refine add_le_add (hs_op e) ((matHsNorm_mul_le_hsNorm_mul_opNorm _ _).trans_eq ?_)
  rw [e,one_mul]
  rfl
end Magnets.Wave
