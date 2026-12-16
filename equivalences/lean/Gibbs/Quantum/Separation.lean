import Gibbs.Quantum.Gibbs
import Mathlib.Tactic.LinearCombination

/-!
# States separate all observables
Even for a complex non-Hermitian mode, some physical density matrix detects it.
-/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace Gibbs.State
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma psd_test_zero {A : Op ι} (h : ∀ ρ : State ι, ρ.mean A = 0)
    {P : Op ι} (hp : P.PosSemidef) : (P*A).trace = 0 := by
  by_cases hz : P.trace = 0
  · simp [hp.trace_eq_zero_iff.mp hz]
  have b := Complex.nonneg_iff.mp hp.trace_nonneg
  have e : ((P.trace.re : ℝ) : ℂ) = P.trace := by
    simpa [← b.2] using Complex.re_add_im P.trace
  have hi : 0 ≤ (P.trace)⁻¹ := by
    rw [← e, ← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr b.1, rfl⟩
  have t : ((P.trace)⁻¹ • P).trace = 1 := by
    rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  have k := h (ofMatrix _ (hp.smul hi) t)
  rw [mean, ofMatrix_mat, Matrix.smul_mul, trace_smul, smul_eq_mul] at k
  exact (mul_eq_zero.mp k).resolve_left (inv_ne_zero hz)

lemma separate_zero {A : Op ι} (h : ∀ ρ : State ι, ρ.mean A = 0) : A = 0 := by
  have tr (M : Op ι) := psd_test_zero h (posSemidef_conjTranspose_mul_self M)
  have ht : A.trace = 0 := by simpa using tr 1
  have k (M : Op ι) : (M*A).trace + (Mᴴ*A).trace = 0 := by
    have u := tr (1 + M)
    simp only [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add,
      one_mul, mul_one, trace_add, tr, ht] at u
    simpa [add_comm] using u
  have b := k (Complex.I • A)
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
    trace_smul, smul_eq_mul, neg_mul] at b
  have r : (A*A).trace - (Aᴴ*A).trace = 0 := by
    apply (mul_eq_zero.mp (show Complex.I * ((A*A).trace - (Aᴴ*A).trace) = 0 by
      rw [mul_sub, sub_eq_add_neg]; exact b)).resolve_left Complex.I_ne_zero
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  linear_combination (k A - r) / 2

theorem detects {A : Op ι} (h : A ≠ 0) : ∃ ρ : State ι, ρ.mean A ≠ 0 := by
  by_contra! hn
  exact h (separate_zero hn)

theorem separates {A B : Op ι} (h : ∀ ρ : State ι, ρ.mean A = ρ.mean B) : A = B :=
  sub_eq_zero.mp <| separate_zero fun ρ => by rw [mean_diff, h, sub_self]

end Gibbs.State
