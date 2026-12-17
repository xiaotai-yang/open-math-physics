import Magnets.Lee.Bridge
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Noncommutative product approximation from a first-order expansion -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Lee
open Filter Topology
variable {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [NormOneClass M] [CompleteSpace M]
  {X Y H : M} {C ε : ℝ} {F G : ℝ → M}

omit [NormedAlgebra ℝ M] [CompleteSpace M] in
lemma telescope (a : ‖X‖ ≤ C) (b : ‖Y‖ ≤ C) (c : 1 ≤ C) (n : ℕ) :
    ‖X^n - Y^n‖ ≤ n*C^n*‖X-Y‖ := by
  have hc := zero_le_one.trans c
  induction n with
  | zero => simp
  | succ n ih =>
    have e : X^(n+1)-Y^(n+1) = (X^n-Y^n)*X + Y^n*(X-Y) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub];abel
    rw [e]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      ((add_le_add (mul_le_mul ih a (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right ((norm_pow_le Y n).trans
          (pow_le_pow_left₀ (norm_nonneg _) b n)) (norm_nonneg _))).trans ?_))
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [mul_le_mul_of_nonneg_right c (show 0 ≤ C^n*‖X-Y‖ by positivity)]

omit [CompleteSpace M] in
lemma local_size (f : HasDerivAt F H 0) (i : F 0 = 1) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖F t‖ ≤ exp ((1+‖H‖)*|t|) := by
  filter_upwards [(hasDerivAt_iff_isLittleO.mp f).def (by norm_num : (0:ℝ)<1)] with t h
  simp only [i,sub_zero,one_mul,Real.norm_eq_abs] at h
  have k := (norm_le_norm_sub_add (F t - 1) (t • H)).trans
    (add_le_add_left h ‖t • H‖)
  rw [norm_smul,Real.norm_eq_abs] at k
  refine (norm_le_norm_sub_add (F t) 1).trans (le_trans ?_
    (add_one_le_exp _))
  rw [norm_one]
  linarith only [k]

omit [CompleteSpace M] [NormOneClass M] in
lemma local_error (f : HasDerivAt F H 0) (g : HasDerivAt G H 0)
    (i : F 0 = G 0) (h : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖F t-G t‖ ≤ ε*|t| := by
  filter_upwards [(hasDerivAt_iff_isLittleO.mp (f.sub g)).def h] with t v
  simpa only [Pi.sub_apply,i,sub_self,sub_zero,smul_zero,Real.norm_eq_abs] using v

end Magnets.Lee
