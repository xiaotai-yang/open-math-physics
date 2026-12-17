import Magnets.Ward.Radial

/-! # A scalar phase with a quadratic remainder -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {Λ S U : Region 2} {o x y z a b : Site 2}
  {m n r s t : ℕ} {u v K ε : ℝ}


def cis (u : ℝ) := Complex.exp (Complex.I*u)

lemma norm_cis (v : ℝ) : ‖cis v‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma conj_cis (v : ℝ) : conj (cis v) = cis (-v) := by
  rw [cis,cis,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,mul_neg,neg_mul]

lemma cis_add (u v : ℝ) : cis (u+v) = cis u*cis v := by
  rw [cis,cis,cis,Complex.ofReal_add,mul_add,Complex.exp_add]

lemma cis_small (u : ℝ) : ‖cis u - 1‖ ≤ 2*|u| := by
  by_cases p : |u| ≤ 1
  · have m : ‖Complex.I*u‖ = |u| := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (m.le.trans p)).trans_eq (by rw [m])
  exact (norm_sub_le _ _).trans (by rw [norm_cis,norm_one];linarith)

lemma cis_second (u : ℝ) : ‖cis u - 1 - Complex.I*u‖ ≤ 3*|u|^2 := by
  have m : ‖Complex.I*u‖ = |u| := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,norm_eq_abs]
  by_cases p : |u| ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le (m.le.trans p)).trans
      (by rw [m];nlinarith [sq_nonneg |u|])
  exact (norm_sub_le _ _).trans ((add_le_add (cis_small _) m.le).trans (by nlinarith))

lemma cis_diff (u v : ℝ) : ‖cis v - cis u‖ ≤ 2 * |v-u| := by
  have e : cis v - cis u = cis u * (cis (v-u)-1) := by
    rw [mul_sub,←cis_add,add_sub_cancel,mul_one]
  rw [e,norm_mul,norm_cis,one_mul]
  exact cis_small _

lemma phase_error (u v w : ℝ) :
    ‖conj (cis w) * (cis v-cis u) - Complex.I*((v-u:ℝ):ℂ)‖ ≤
      (3*|v-u|+2*|u-w|)*|v-u| := by
  have e : conj (cis w) * (cis v-cis u) - Complex.I*((v-u:ℝ):ℂ) =
      cis (u-w)*(cis (v-u)-1-Complex.I*((v-u:ℝ):ℂ)) +
      (cis (u-w)-1)*(Complex.I*((v-u:ℝ):ℂ)) := by
    rw [conj_cis,sub_eq_add_neg u w,cis_add]
    have h : cis u*cis (v-u) = cis v := by rw [←cis_add,add_sub_cancel]
    rw [←h]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_cis,one_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,norm_eq_abs]
  exact (add_le_add (cis_second _) (mul_le_mul_of_nonneg_right (cis_small _)
    (abs_nonneg _))).trans_eq (by ring)

end Magnets.Ward
