import JointAreaLaws.Lower.Buckets

/-! A one-site reference energy with bounded partition function. -/
noncomputable section
namespace JointAreaLaws.Lower
open Gibbs Matrix Real Finset

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

theorem energy_diag (E : Energy X) :
    E.Uᴴ * E.mat * E.U = diagonal fun i => (E.E i : ℂ) := by
  rw [Energy.mat,← Matrix.mul_assoc,← Matrix.mul_assoc,E.star_mul_U,one_mul,
    Matrix.mul_assoc,E.star_mul_U,mul_one]

theorem projection_value (E : Energy X) (h : E.mat*E.mat = E.mat) (i : X) :
    E.E i = 0 ∨ E.E i = 1 := by
  let L := diagonal (fun j => (E.E j : ℂ))
  have hs : L*L = L := by
    unfold L
    rw [← energy_diag E,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc _ E.U E.Uᴴ,E.U_mul_star,mul_one,Matrix.mul_assoc _ E.mat E.mat,h]
  have he := congrArg (fun M => (M i i).re) hs
  simp only [L,diagonal_mul_diagonal,diagonal_apply_eq,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero] at he
  apply or_iff_not_imp_left.mpr
  intro hi
  exact mul_left_cancel₀ hi (show E.E i * E.E i = E.E i * 1 by simpa using he)

theorem trace_energy (E : Energy X) : E.mat.trace.re = ∑ i,E.E i := by
  rw [Energy.mat,trace_mul_cycle,E.star_mul_U,one_mul,trace_diagonal,Complex.re_sum]
  simp

def resHeat (b : X → J) (r : ℝ) : Energy X := by
  let D := Energy.ofHermitian (residual b) (res_star b)
  exact ⟨D.U,D.unit,fun i => r*D.E i⟩

omit [Fintype J] in
theorem resHeat_mat (b : X → J) (r : ℝ) : (resHeat b r).mat = (r:ℂ) • residual b := by
  let D := Energy.ofHermitian (residual b) (res_star b)
  have he : D.mat = residual b := Energy.ofHermitian_mat _ _
  change D.U * diagonal (fun i => ((r * D.E i : ℝ):ℂ)) * D.Uᴴ = _
  rw [← he,Energy.mat,← Matrix.smul_mul,← Matrix.mul_smul,← diagonal_smul]
  simp [Pi.smul_def]

theorem resHeat_bound (b : X → J) (r : ℝ) :
    (resHeat b r).Z ≤ Fintype.card J + Fintype.card X * exp (-r) := by
  let D := Energy.ofHermitian (residual b) (res_star b)
  have he : D.mat = residual b := Energy.ofHermitian_mat _ _
  have hv := projection_value D (by rw [he,res_sq])
  have hsum : ∑ i, (1-D.E i) ≤ Fintype.card J := by
    rw [sum_sub_distrib,← trace_energy,he,residual,trace_sub,trace_one,Complex.sub_re,
      Complex.natCast_re,sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith [avg_trace b]
  change ∑ i, exp (-(r*D.E i)) ≤ _
  calc
    _ ≤ ∑ i, (1-D.E i+exp (-r)) := by
      apply sum_le_sum
      intro i _
      rcases hv i with h|h <;> simp [h,(exp_pos _).le]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      exact add_le_add_left hsum _

end JointAreaLaws.Lower
