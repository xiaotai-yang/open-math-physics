import JointAreaLaws.Functional
import JointAreaLaws.Mutual

/-!
An information lower bound from a diagonal or nondiagonal test. Measuring
the computational basis is enough to exploit a distribution of addresses.
The bound uses the actual quantum marginals, without assuming a classical
state, a product eigenbasis, or purity.
-/
noncomputable section
namespace JointAreaLaws.Lower
open Matrix Gibbs Real CkgGap Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder MatrixOrder
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

/-- Quantum variational estimate followed by Golden–Thompson. -/
theorem test_inequality (ρ : State (ι × κ)) (hp : ρ.mat.PosDef)
    (A : Op (ι × κ)) (ha : A.IsHermitian) :
    (ρ.mean A).re - log ((independent ρ).mean (hermFn ha exp)).re ≤ mutualInfo ρ := by
  have hl : (left ρ).mat.PosDef := by rw [left_mat]; exact posDef_matPtrace2 hp
  have hr : (right ρ).mat.PosDef := by rw [right_mat]; exact posDef_matPtrace1 hp
  have h := matKron_posDef hl hr
  let B := hermFn h.1 log
  have hb : B.IsHermitian := hermFn_isHermitian _ _
  have gv := gibbs_variational (hb.add ha) hp (by rw [ρ.trace_mat,Complex.one_re])
  have gt := golden_thompson hb ha
  rw [show hermFn hb exp = matKron (left ρ).mat (right ρ).mat from hermFn_exp_log h] at gt
  have he : 0 < (hermFn (hb.add ha) exp).trace.re :=
    (Complex.pos_iff.mp (hermFn_posDef_exp (hb.add ha)).trace_pos).1
  have hi := gv.trans (log_le_log he gt)
  have e : (independent ρ).mat = matKron (left ρ).mat (right ρ).mat := State.prod_mat _ _
  have hB : (ρ.mean B).re = (left ρ).negEntropy + (right ρ).negEntropy := by
    unfold B
    rw [matKron_hermFn_log hl hr,State.mean_add,Complex.add_re,← (left ρ).log_self,
      ← (right ρ).log_self,spectral_eval,spectral_eval,left_mean,right_mean]
    rfl
  rw [← S_eq_vn ρ,Matrix.mul_add,trace_add,Complex.add_re] at hi
  change (ρ.mean B).re + (ρ.mean A).re + S ρ ≤ _ at hi
  rw [hB] at hi
  rw [mutualInfo,S,S]
  change _ - log ((independent ρ).mat * _).trace.re ≤ _
  rw [e]
  linarith

def diag (ρ : State ι) (i : ι) := (ρ.mat i i).re

omit [Nonempty ι] in
theorem diag_nonneg (ρ : State ι) (i : ι) : 0 ≤ diag ρ i :=
  (Complex.nonneg_iff.mp ρ.psd.diag_nonneg).1

omit [Nonempty ι] in
theorem diag_sum (ρ : State ι) : ∑ i, diag ρ i = 1 := by
  have e := congrArg Complex.re ρ.trace_mat
  simpa only [diag,Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re] using e

omit [Nonempty ι] [Nonempty κ] in
theorem diag_prod (ρ : State ι) (σ : State κ) (i : ι × κ) :
    diag (ρ.prod σ) i = diag ρ i.1 * diag σ i.2 := by
  simp only [diag,State.prod_mat,kroneckerMap_apply,Complex.mul_re,
    (Complex.nonneg_iff.mp (ρ.psd.diag_nonneg (i := i.1))).2.symm,zero_mul,sub_zero]

omit [Nonempty ι] in
theorem diag_test (ρ : State ι) (g : ι → ℝ) :
    (ρ.mean (Matrix.diagonal fun i => (g i : ℂ))).re = ∑ i, diag ρ i * g i := by
  simp [State.mean,Matrix.trace,Matrix.mul_diagonal,Complex.mul_re,diag]

theorem diagonal_information (ρ : State (ι × κ)) (hp : ρ.mat.PosDef) (g : ι × κ → ℝ) :
    (∑ i, diag ρ i * g i) - log (∑ i, diag (independent ρ) i * exp (g i)) ≤ mutualInfo ρ := by
  let A := Matrix.diagonal fun i => (g i : ℂ)
  have ha : A.IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [A,h,Ne.symm]
  have he : hermFn ha exp = Matrix.diagonal (fun i => (exp (g i):ℂ)) := by
    simpa using hermFn_eq_of_unitary_diag ha (one_mem (unitaryGroup (ι × κ) ℂ)) g
      (by simp [A]) exp
  have h := test_inequality ρ hp A ha
  rw [he,diag_test,diag_test _ (fun i => exp (g i))] at h
  exact h

def prob (ρ : State ι) (E : Finset ι) := ∑ i ∈ E, diag ρ i

omit [Nonempty ι] in
theorem prob_nonneg (ρ : State ι) (E : Finset ι) : 0 ≤ prob ρ E :=
  sum_nonneg fun _ _ => diag_nonneg _ _

theorem event_information (ρ : State (ι × κ)) (hp : ρ.mat.PosDef)
    (E : Finset (ι × κ)) (t : ℝ) (ht : prob (independent ρ) E ≤ exp (-t)) :
    prob ρ E * t - log 2 ≤ mutualInfo ρ := by
  let g (i : ι × κ) := if i ∈ E then t else (0:ℝ)
  have h := diagonal_information ρ hp g
  have he : ∑ i, diag ρ i * g i = prob ρ E * t := by
    simp [g,mul_ite,prob,Finset.sum_mul]
  rw [he] at h
  let σ := independent ρ
  have h₁ : ∑ i, diag σ i * exp (g i) ≤ 2 := by
    calc
      _ ≤ ∑ i, (diag σ i + if i ∈ E then diag σ i * exp t else 0) := by
        apply sum_le_sum; intro i _
        by_cases hi : i ∈ E
        · simp [g,hi,diag_nonneg]
        · simp [g,hi]
      _ = 1 + prob σ E * exp t := by
        rw [sum_add_distrib,diag_sum,← sum_filter,filter_mem_eq_inter,univ_inter,prob,Finset.sum_mul]
      _ ≤ 2 := by
        have e := mul_le_mul_of_nonneg_right ht (exp_pos t).le
        rw [← exp_add,neg_add_cancel,exp_zero] at e
        unfold σ; linarith
  have h₂ : 0 < ∑ i, diag σ i * exp (g i) := by
    have hp' : ∃ i, 0 < diag σ i := by
      by_contra! hn
      have he := sum_nonpos (s := univ) fun i _ => hn i
      rw [diag_sum] at he
      linarith
    obtain ⟨i,hi⟩ := hp'
    exact sum_pos' (fun _ _ => mul_nonneg (diag_nonneg _ _) (exp_pos _).le)
      ⟨i,mem_univ i,mul_pos hi (exp_pos _)⟩
  have hle := log_le_log h₂ h₁
  unfold σ at hle
  linarith

end JointAreaLaws.Lower
