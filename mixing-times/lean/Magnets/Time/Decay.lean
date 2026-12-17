import Magnets.Time.Basic

/-!
# Trace norm upper bound from finite-volume KMS relaxation
We keep the energy cost explicit for use on connected components.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
open scoped ComplexOrder
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma norm_density (ρ : State ι) : ‖ρ.mat‖ ≤ 1 := by
  rw [State.mat,State.eval,CStarRing.norm_mul_mem_unitary _
    (show ρ.Uᴴ ∈ unitary (Op ι) from Unitary.star_mem ρ.unit),
    CStarRing.norm_mem_unitary_mul _ ρ.unit,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  simpa [Real.norm_of_nonneg (ρ.pos i)] using (ρ.prob_le_one i)

lemma norm_power_half (D : Energy ι) : ‖D.power (1/2)‖ ≤ exp (‖D.mat‖/2) := by
  rw [Energy.power,Energy.fromBasis,CStarRing.norm_mul_mem_unitary _
    (show D.Uᴴ ∈ unitary (Op ι) from Unitary.star_mem D.unit),
    CStarRing.norm_mem_unitary_mul _ D.unit,l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (exp_nonneg _)]
  intro i
  rw [Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _),exp_le_exp]
  linarith [(le_abs_self (D.E i)).trans (D.energy_bound i)]

def test (D : Energy ι) (ρ : State ι) :=
  (D.Z:ℂ) • (D.power (1/2) * ρ.mat * D.power (1/2))

variable [Nonempty ι]

lemma test_eval (D : Energy ι) (ρ : State ι) (B : Op ι) :
    D.form (test D ρ) B = ρ.mean B := by
  have z : (D.Z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.Z_pos.ne'
  rw [test,D.form_smul_left,Complex.conj_ofReal,Energy.form,mul_div_cancel₀ _ z,
    kms,conjTranspose_mul,conjTranspose_mul,D.power_star,ρ.psd.isHermitian.eq,← D.power_root,
    Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (D.power (1/2))]
  simp only [Matrix.mul_assoc]
  rw [D.power_mul,neg_add_cancel,D.power_zero,mul_one,← Matrix.mul_assoc (D.power _),
    D.power_mul,add_neg_cancel,D.power_zero,one_mul,State.mean]

lemma test_bound (D : Energy ι) (ρ : State ι) :
    ‖test D ρ‖ ≤ exp (log (Fintype.card ι) + 2*‖D.mat‖) := by
  rw [test,norm_smul,Complex.norm_real,Real.norm_of_nonneg D.Z_pos.le]
  have b := norm_power_half D
  have k := (norm_mul_le (D.power (1/2)) ρ.mat).trans
    (mul_le_mul b (norm_density ρ) (norm_nonneg _) (exp_nonneg _))
  have p := (norm_mul_le _ (D.power (1/2))).trans
    (mul_le_mul k b (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left p D.Z_pos.le).trans ?_
  conv_lhs => lhs; rw [← exp_log D.Z_pos]
  rw [mul_one,← exp_add,← exp_add,exp_le_exp]
  linarith [D.log_Z_le]

end

theorem decay (g : GapAt S.sampler S.target γ) (ht : 0 ≤ t)
    (ρ : State S.Space) (B : Op S.Space) :
    ‖ρ.mean (flow S.sampler t B) - S.target.mean B‖ ≤
    4 * exp (S.size * log 2 + 2*‖S.energy.mat‖ - γ*t) * ‖B‖ := by
  have q := g.long_time ht (test S.energy ρ) B
  have a := test_eval S.energy ρ 1
  rw [Energy.form_right,State.mean_one] at a
  change conj (S.target.mean (test S.energy ρ)) = 1 at a
  rw [test_eval,a,one_mul] at q
  have b := test_bound S.energy ρ
  rw [S.card_space,Nat.cast_pow,Nat.cast_ofNat,log_pow] at b
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [sub_eq_neg_add,← neg_mul,exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)

theorem upper_of_gap (g : GapAt S.sampler S.target γ) (hg : 0 < γ) :
    Upper S ((S.size * log 2 + 2*‖S.energy.mat‖ + log 8)/γ) := by
  have h : 0 ≤ ((S.size * log 2 + 2*‖S.energy.mat‖ + log 8)/γ) := by
    have := log_nonneg (show (1:ℝ) ≤ 8 by norm_num)
    have := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    positivity
  apply At.upper
  refine ⟨h,fun ρ B => (decay g h ρ B).trans ?_⟩
  rw [mul_div_cancel₀ _ hg.ne',sub_add_cancel_left,exp_neg,exp_log (by norm_num)]
  norm_num

end Magnets
