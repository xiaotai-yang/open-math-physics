import JointAreaLaws.Domination
import JointAreaLaws.Schmidt
import JointAreaLaws.Statements

/-!
Theorem 1 reduced to the half-power estimate. Only the reference state must
have full rank. All traces and entropies here use the physical matrix.
-/
noncomputable section
namespace JointAreaLaws
open Gibbs CkgGap Matrix Real Finset
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem pd_state {σ : State ι} (hσ : σ.Faithful) : σ.mat.PosDef := by
  apply posDef_unitary_conj _ σ.unit
  rw [posDef_diagonal_iff]
  exact fun i => Complex.zero_lt_real.mpr (hσ i)

/-- The normalized Gibbs variational inequality, allowing singular ρ. -/
theorem gibbs_test [Nonempty ι] (ρ : State ι) {P : Op ι} (hp : P.PosDef) :
    S ρ + (ρ.mean (hermFn hp.1 log)).re ≤ log P.trace.re := by
  let E := Energy.ofHermitian (-(hermFn hp.1 log)) (hermFn_isHermitian hp.1 log).neg
  have em : E.mat = -hermFn hp.1 log := Energy.ofHermitian_mat _ _
  have h := ρ.entropy_nonneg E.gibbs E.faithful
  have hz := E.partition_mat
  have en : -E.mat = hermFn hp.1 log := by rw [em]; exact neg_neg _
  rw [Gibbs.partition, en, hermFn_exp_eq_normedExp (hermFn_isHermitian hp.1 log),
    hermFn_exp_log hp] at hz
  rw [E.entropy_formula, em, State.mean_neg, Complex.neg_re] at h
  rw [S, hz, Complex.ofReal_re]
  linarith

theorem log_root {P : Op ι} (hp : P.PosDef) :
    hermFn hp.1 log = (2 : ℂ) • hermFn (pd_root hp).1 log := by
  rw [hermFn_comp]
  unfold hermFn
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
  congr 2
  apply congrArg diagonal
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    log_sqrt (hp.eigenvalues_pos i).le, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem log_product_bound {σ : State (ι × κ)} (hσ : σ.mat.PosDef)
    {P : Op ι} {Q : Op κ} (hp : P.PosDef) (hq : Q.PosDef)
    (h : σ.eval sqrt ≤ matKron (hermFn hp.1 sqrt) (hermFn hq.1 sqrt)) :
    σ.eval log ≤ matKron (hermFn hp.1 log) (1 : Op κ) +
      matKron (1 : Op ι) (hermFn hq.1 log) := by
  rw [spectral_eval] at h ⊢
  have he := op_monotone_log (pd_root hσ) (matKron_posDef (pd_root hp) (pd_root hq)) h
  rw [matKron_hermFn_log (pd_root hp) (pd_root hq)] at he
  rw [log_root hσ, log_root hp, log_root hq]
  convert add_le_add he he using 1
  · simp [two_smul]
  · ext a b
    simp [matKron, two_smul]
    ring

theorem mi_of_product_bound [Nonempty ι] [Nonempty κ] (ρ σ : State (ι × κ))
    {P : Op ι} {Q : Op κ} (hp : P.PosDef) (hq : Q.PosDef)
    (h : σ.eval log ≤ matKron (hermFn hp.1 log) (1 : Op κ) +
      matKron (1 : Op ι) (hermFn hq.1 log)) :
    mutualInfo ρ ≤ ρ.entropy σ + log P.trace.re + log Q.trace.re := by
  have hmean := (Complex.nonneg_iff.mp (ρ.mean_nonneg (Matrix.le_iff.mp h))).1
  rw [State.mean_diff, State.mean_add, Complex.sub_re, Complex.add_re] at hmean
  have hl := gibbs_test (left ρ) hp
  have hr := gibbs_test (right ρ) hq
  rw [left_mean] at hl
  rw [right_mean] at hr
  change 0 ≤ (ρ.mean (hermFn hp.1 log ⊗ₖ (1 : Op κ))).re +
    (ρ.mean ((1 : Op ι) ⊗ₖ hermFn hq.1 log)).re - (ρ.mean (σ.eval log)).re at hmean
  rw [mutualInfo, State.entropy, State.mean_diff, Complex.sub_re, ρ.log_self]
  unfold S at hl hr ⊢
  linarith

theorem hs_smul (z : ℂ) (M : Op ι) : matHsNorm (z • M) = ‖z‖ * matHsNorm M := by
  rw [← schattenNorm_two, ← schattenNorm_two, schattenNorm_smul (by norm_num : (0 : ℝ) < 2)]

theorem balanced (X : Op (ι × κ)) :
    ∃ (L : ι × ι → Op ι) (R : ι × ι → Op κ), X = ∑ i, L i ⊗ₖ R i ∧
    (leftGram L).trace.re = schmidtSum X ∧ (rightGram R).trace.re = schmidtSum X := by
  obtain ⟨L,R,e,hl,hr⟩ := schmidt_decomposition X
  let s := singVals (flatten X)
  have hs : ∀ i, 0 ≤ s i := singVals_nonneg _
  let P (i : ι × ι) := (√(s i) : ℂ) • L i
  let Q (i : ι × ι) := (√(s i) : ℂ)⁻¹ • R i
  refine ⟨P,Q,?_,?_,?_⟩
  · rw [e]
    apply sum_congr rfl
    intro i _
    unfold P Q
    rw [smul_kronecker, kronecker_smul, smul_smul]
    rcases (hs i).eq_or_lt with h|h
    · have z : R i = 0 := (schattenNorm_eq_zero_iff (by norm_num : (0:ℝ) < 2) _).mp
        (by rw [schattenNorm_two, hr]; exact h.symm)
      simp [z]
    · rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr h).ne'), one_smul]
  · rw [leftGram, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm]
    change matHsNormSq (P i) = s i
    unfold P
    rw [← matHsNorm_sq, hs_smul, hl, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt (hs i)]
  · rw [rightGram, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    change matHsNormSq (Q i) = s i
    rw [← matHsNorm_sq]
    unfold Q
    rw [hs_smul, hr, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]
    change ((√(s i))⁻¹ * s i)^2 = s i
    rcases (hs i).eq_or_lt with h|h
    · simp [← h]
    · rw [mul_pow, inv_pow, sq_sqrt h.le, sq (s i), ← mul_assoc, inv_mul_cancel₀ h.ne',
        one_mul]

/-- The exact information-versus-projective-cost inequality for arbitrary
states and any faithful reference (no locality assumption). -/
theorem mutual_le_projective [Nonempty ι] [Nonempty κ] (ρ σ : State (ι × κ))
    (hσ : σ.Faithful) :
    mutualInfo ρ ≤ ρ.entropy σ + 2 * log (projective 2 (σ.eval sqrt)) := by
  have hs := pd_state hσ
  have hx : (σ.eval sqrt).PosDef := by rw [spectral_eval]; exact pd_root hs
  obtain ⟨L,R,e,hL,hR⟩ := balanced (σ.eval sqrt)
  obtain ⟨hp,hq,h⟩ := product_domination hx L R e
  have k := mi_of_product_bound ρ σ hp hq (log_product_bound hs hp hq h)
  rw [hL,hR] at k
  rw [projective_two]
  linarith

end JointAreaLaws
