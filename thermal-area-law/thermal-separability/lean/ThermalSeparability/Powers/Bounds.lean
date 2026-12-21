import ThermalSeparability.Powers.Pressure

/-! Bounds uniform at vanishing exponents and exact homogeneity. -/
noncomputable section
namespace ThermalSeparability.Powers
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder Topology

variable {A : Type} [Fintype A] [DecidableEq A] {X : Op A} {t : ℝ}

theorem top_eigen_le (h : X.PosDef) (i : A) : h.1.eigenvalues i ≤ ‖X‖ := by
  let E := Energy.ofHermitian X h.1
  have he : (E.E i) = h.1.eigenvalues i := rfl
  have hi := (le_abs_self _).trans (E.energy_bound i)
  rwa [he, show E.mat = X from Energy.ofHermitian_mat _ _] at hi

theorem mass_sum (h : X.PosDef) (t : ℝ) :
    mass t X = ∑ i, h.1.eigenvalues i ^ t⁻¹ := by
  rw [mass,pw_spec h,hermFn_trace]
  simp

theorem fee_one (h : X.PosDef) : fee 1 X = log X.trace.re := by
  rw [fee,if_pos zero_lt_one,one_mul,mass,inv_one,pw_one h]

variable [Nonempty A]

theorem top_eigen (h : X.PosDef) : ∃ i, h.1.eigenvalues i = ‖X‖ := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ h.1.eigenvalues univ_nonempty
  refine ⟨i, le_antisymm (top_eigen_le h i) ?_⟩
  have he : ‖X‖ = ‖fun j => (h.1.eigenvalues j : ℂ)‖ := by
    change opNorm X = _
    exact (congrArg opNorm (hermFn_eq_spectral h.1).symm).trans (hermFn_opNorm h.1 id)
  rw [he]
  apply (pi_norm_le_iff_of_nonneg (h.eigenvalues_pos i).le).mpr
  intro j
  rw [Complex.norm_real,norm_of_nonneg (h.eigenvalues_pos j).le]
  exact hi j (mem_univ _)

theorem pd_norm (h : X.PosDef) : 0 < ‖X‖ := by
  obtain ⟨i,hi⟩ := top_eigen h
  exact (h.eigenvalues_pos i).trans_eq hi

theorem mass_lower (h : X.PosDef) (t : ℝ) : ‖X‖ ^ t⁻¹ ≤ mass t X := by
  obtain ⟨i,hi⟩ := top_eigen h
  rw [← hi,mass_sum h]
  exact single_le_sum (f := fun j => h.1.eigenvalues j ^ t⁻¹)
    (fun j _ => rpow_nonneg (h.eigenvalues_pos j).le _) (mem_univ i)

omit [Nonempty A] in
theorem mass_upper (h : X.PosDef) (ht : 0 < t) :
    mass t X ≤ Fintype.card A * ‖X‖ ^ t⁻¹ := by
  rw [mass_sum h]
  have he (i : A) : h.1.eigenvalues i ^ t⁻¹ ≤ ‖X‖ ^ t⁻¹ :=
    rpow_le_rpow (h.eigenvalues_pos i).le (top_eigen_le h i) (by positivity)
  exact (sum_le_sum fun i _ => he i).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem fee_lower (h : X.PosDef) (t : ℝ) : log ‖X‖ ≤ fee t X := by
  unfold fee
  split
  · rename_i ht
    have he := log_le_log (rpow_pos_of_pos (pd_norm h) _) (mass_lower h t)
    rw [log_rpow (pd_norm h)] at he
    simpa [← mul_assoc, ht.ne'] using mul_le_mul_of_nonneg_left he ht.le
  · exact le_rfl

theorem fee_upper (h : X.PosDef) (ht : 0 ≤ t) :
    fee t X ≤ log ‖X‖ + t * log (Fintype.card A) := by
  rcases ht.eq_or_lt with e|e
  · rw [←e,fee_zero,zero_mul,add_zero]
  rw [fee,if_pos e]
  have he := log_le_log (mass_pos h _) (mass_upper h e)
  rw [log_mul (by positivity) (rpow_pos_of_pos (pd_norm h) _).ne',log_rpow (pd_norm h)] at he
  apply (mul_le_mul_of_nonneg_left he e.le).trans_eq
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ e.ne',one_mul,add_comm]

theorem fee_scale (h : X.PosDef) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    fee t ((c:ℂ) • X) = log c + fee t X := by
  by_cases ht : 0 < t
  · simp only [fee,if_pos ht,mass,pw_scalar h _ hc,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
    have hp := mass_pos h t
    unfold mass at hp
    rw [log_mul (rpow_pos_of_pos hc _).ne' hp.ne',log_rpow hc,
      mul_add,←mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul]
  simp only [fee,if_neg ht,norm_smul,Complex.norm_real,norm_of_nonneg hc.le]
  exact log_mul hc.ne' (pd_norm h).ne'

theorem orientation (h : X.PosDef) (t : ℝ) :
    fee t ((‖X‖⁻¹:ℂ) • X) = fee t X - log ‖X‖ := by
  rw [← Complex.ofReal_inv,fee_scale h t (inv_pos.mpr (pd_norm h)),log_inv]
  ring

theorem fee_identity (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (ht : 0 ≤ t) :
    fee t (1:Op A) = t*log (Fintype.card A) := by
  rcases ht.eq_or_lt with e|e
  · simp [←e,fee_zero]
  have he : lg (1:Op A) = 0 := by
    have h : NormedSpace.exp (0:Op A) = 1 := NormedSpace.exp_zero
    have g := hermFn_log_exp (show (0:Op A).IsHermitian by simp)
    have hh : (0:Op A).IsHermitian := by simp
    have he := h.symm.trans (hermFn_exp_eq_normedExp hh)
    exact (lg_spec isHermitian_one).trans ((hermFn_congr _ _ he log).trans g)
  simp [fee,e,mass,pw,he]

end ThermalSeparability.Powers
