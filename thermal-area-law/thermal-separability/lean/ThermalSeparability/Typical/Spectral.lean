import ThermalSeparability.Typical.Projection

/-! Two local estimates. A low-rank support admits a cheap *invertible*
factor fixing its range exactly. Every factor splits into a low-rank
piece and a remainder of small operator norm. -/
noncomputable section
namespace ThermalSeparability.Typical
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Filter Powers
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology Kronecker

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq E] {X Y : Op A} {ρ : State A}

variable {u k : ℝ}

theorem trace_sum (h : X.IsHermitian) : X.trace.re = ∑ i, h.eigenvalues i := by
  have e : trace X = ∑ i, (h.eigenvalues i : ℂ) := h.trace_eq_sum_eigenvalues
  rw [e,←Complex.ofReal_sum,Complex.ofReal_re]

theorem mass_contract (h : X.PosDef) (hn : ‖X‖ ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) :
    mass u X ≤ X.trace.re := by
  rw [mass_sum h,trace_sum h.1]
  exact sum_le_sum fun i _ => rpow_le_self_of_le_one (h.eigenvalues_pos i).le
    ((top_eigen_le h i).trans hn) ((one_le_inv₀ hu).mpr hu')

theorem Projection.fill [Nonempty A] (h : Projection X) (ht : X.trace.re ≤ exp k)
    (hk : 0 ≤ k) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ C : Op A, C.PosDef ∧ C*X = X ∧ fee u C ≤ u*(k+1) := by
  let d := (Fintype.card A:ℝ)⁻¹
  have hp : 0 < (Fintype.card A:ℝ) := by positivity
  have hd : 0 < d := inv_pos.mpr hp
  have hd' : d ≤ 1 := (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  let C := (d:ℂ) • (1:Op A) + ((1-d:ℝ):ℂ) • X
  have hc : C.PosDef := (posDef_smul_real PosDef.one hd).add_posSemidef
    (h.psd.smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hd',rfl⟩))
  have hn : ‖C‖ ≤ 1 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,norm_one,
      norm_of_nonneg hd.le,norm_of_nonneg (sub_nonneg.mpr hd')]
    nlinarith [h.contract]
  have ht' : C.trace.re ≤ exp (k+1) := by
    unfold C
    rw [trace_add,Complex.add_re,trace_smul,trace_smul,trace_one,
      smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.natCast_re,exp_add]
    have e : d * (Fintype.card A:ℝ) = 1 := inv_mul_cancel₀ hp.ne'
    have hn' := (Complex.nonneg_iff.mp h.psd.trace_nonneg).1
    have he := one_le_exp_iff.mpr hk
    have hb := mul_le_mul_of_nonneg_left (add_one_le_exp (1:ℝ)) (exp_pos k).le
    nlinarith
  refine ⟨C,hc,?_,?_⟩
  · unfold C
    rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,h.sq,←add_smul,
      ←Complex.ofReal_add,add_sub_cancel,Complex.ofReal_one,one_smul]
  · rw [fee,if_pos hu]
    exact mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (mass_pos hc _)).mpr
      ((mass_contract hc hn hu hu').trans ht')) hu.le

theorem cutoff_scalar {x M : ℝ} (hx : 0 < x) (hm : 0 < M) (hu : 0 < u)
    (he : exp (u*log M - u*k) < x) : 1 ≤ (exp k/M) * x ^ u⁻¹ := by
  have e := (lt_log_iff_exp_lt hx).mpr he
  have hi : log M ≤ k + log (x ^ u⁻¹) := by
    rw [log_rpow hx]
    apply (mul_le_mul_iff_right₀ hu).mp
    rw [mul_add,←mul_assoc u u⁻¹,mul_inv_cancel₀ hu.ne',one_mul]
    linarith
  rw [div_mul_eq_mul_div,one_le_div hm]
  exact (log_le_log_iff hm (mul_pos (exp_pos _) (rpow_pos_of_pos hx _))).mp
    (by rwa [log_mul (exp_pos k).ne' (rpow_pos_of_pos hx _).ne',log_exp])

theorem cutoff [Nonempty A] (h : X.PosDef) (hu : 0 < u) (k : ℝ) :
    ∃ E : Op A, Projection E ∧ E.trace.re ≤ exp k ∧
      ‖X*(1-E)‖ ≤ exp (fee u X-u*k) := by
  let b := exp (fee u X-u*k)
  let f := fun x : ℝ => if b < x then (1:ℝ) else 0
  let g := fun x : ℝ => if b < x then (0:ℝ) else 1
  let E := hermFn h.1 f
  have he : Projection E := by
    refine ⟨hermFn_isHermitian _ _,?_⟩
    unfold E
    rw [hermFn_mul]
    apply spectral_eq
    intro i;unfold f;split <;> simp
  refine ⟨E,he,?_,?_⟩
  · have hm := mass_pos h u
    have eq : E.trace.re = ∑ i, f (h.1.eigenvalues i) := by
      unfold E
      rw [hermFn_trace,←Complex.ofReal_sum,Complex.ofReal_re]
    rw [eq]
    calc
      _ ≤ ∑ i, exp k / mass u X * (h.1.eigenvalues i)^u⁻¹ := by
        refine sum_le_sum fun i _ => ?_
        have hp := h.eigenvalues_pos i
        unfold f
        split
        · rename_i k'
          apply cutoff_scalar hp hm hu
          rwa [←show fee u X = u*log (mass u X) by rw [fee,if_pos hu]]
        · positivity
      _ = exp k := by rw [←Finset.mul_sum,← mass_sum h,div_mul_cancel₀ _ hm.ne']
  have hg : (1:Op A)-E = hermFn h.1 g := by
    rw [sub_eq_iff_eq_add]
    unfold E
    rw [←hermFn_add]
    apply (hermFn_one h.1).symm.trans
    exact spectral_eq _ fun i => by unfold f g;split <;> norm_num
  rw [hg]
  conv_lhs => arg 1; lhs; rw [← hermFn_eq_spectral h.1]
  rw [hermFn_mul]
  change opNorm _ ≤ b
  rw [hermFn_opNorm]
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  intro i
  rw [Complex.norm_real]
  change ‖h.1.eigenvalues i * g _‖ ≤ b
  unfold g
  split
  · rw [mul_zero,norm_zero]; exact (exp_pos _).le
  · rename_i e
    rw [mul_one,norm_of_nonneg (h.eigenvalues_pos i).le]
    exact le_of_not_gt e

end ThermalSeparability.Typical
