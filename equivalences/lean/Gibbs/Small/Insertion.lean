import Gibbs.Analysis.Speed
import Gibbs.Quantum.Gibbs
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Sliding one insertion in a complex partition function

No commutation or positivity assumptions on H, A, B are needed. This file
differentiates the unnormalized test and records a coarse finite-volume bound.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Weak
open NormedSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def test (H A : Op ι) := trace (A * exp H)

def slide (H A B : Op ι) (t : ℝ) :=
  trace (A * exp (t • H) * B * exp ((1 - t) • H))

omit [Fintype ι] [DecidableEq ι] in
lemma zero_time (H : Op ι) : (0:ℝ) • H = 0 := by
  ext i j : 1
  simp [Matrix.smul_apply]

omit [Fintype ι] [DecidableEq ι] in
lemma unit_time (H : Op ι) : (1:ℝ) • H = H := by
  ext i j : 1
  simp [Matrix.smul_apply]

lemma slide_zero (H A B : Op ι) : slide H A B 0 = test H (A*B) := by
  simp only [slide, zero_time H, exp_zero, mul_one, sub_zero, unit_time H, test]

lemma slide_one (H A B : Op ι) : slide H A B 1 = test H (B*A) := by
  rw [slide, unit_time H, sub_self, zero_time H, exp_zero, mul_one,
    trace_mul_comm, ← mul_assoc, test]


lemma slide_deriv (H A B : Op ι) (t : ℝ) :
    HasDerivAt (slide H A B) (slide H A (H*B - B*H) t) t := by
  let L : Op ι →L[ℝ] ℂ := (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have h := ((hasDerivAt_exp_smul_const H t).const_mul A).mul_const B
  have k := (hasDerivAt_exp_smul_const' H (1-t)).scomp t
    ((hasDerivAt_id' t).const_sub 1)
  have u := L.hasFDerivAt.comp_hasDerivAt t (h.mul k)
  simp only [Function.comp_apply, neg_smul, one_smul, mul_neg,
    ← sub_eq_add_neg, ← mul_assoc] at u
  unfold slide
  rw [Matrix.mul_sub, Matrix.sub_mul, ← mul_assoc, ← mul_assoc]
  exact u

lemma slide_finite (H : Op ι) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : Op ι) (t : ℝ),
    t ∈ Set.Icc (0:ℝ) 1 → ‖slide H A B t‖ ≤ C * ‖A‖ * ‖B‖ := by
  let L : Op ι →L[ℝ] ℂ := (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have k : Continuous (fun t : ℝ => ‖exp (t • H)‖) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const H t).continuousAt.norm
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) k.continuousOn
  refine ⟨‖L‖ * ‖exp (v • H)‖ ^ 2, by positivity, fun A B t ht => ?_⟩
  have a : 1 - t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  calc
    _ ≤ ‖L‖ * ‖A * exp (t • H) * B * exp ((1-t) • H)‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖A‖ * ‖exp (v • H)‖ * ‖B‖ * ‖exp (v • H)‖) := by
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg L)
      apply (norm_mul_le _ _).trans
      apply mul_le_mul _ (hv a) (norm_nonneg _) (by positivity)
      apply (norm_mul_le _ _).trans
      exact mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (hv ht) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

lemma test_inverse [Nonempty ι] (H : Op ι) : test H (exp (-H)) ≠ 0 := by
  rw [test, ← Matrix.exp_add_of_commute (-H) H (Commute.refl H).neg_left, neg_add_cancel,
    exp_zero, trace_one]
  exact_mod_cast Fintype.card_ne_zero

end Gibbs.Weak
