import Gibbs.Averaging.Derivative

/-! # A resolvent estimate for a growing family of observations -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Averaging
open CkgGap Double Alignment Purity CompactChange Register Register.Vacuum Rotation
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {L : Generator μ}
  {a b c x y δ ε T r : ℝ} {A B H P Q U X Y : Op μ} {ρ σ τ : State μ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma end_bound (F : Op μ →L[ℝ] E) (h : B - L B = A)
    (c : ℝ) (g : ∀ t : ℝ, 0 ≤ t → ‖F (flow L t A)‖ ≤ x*c*exp ((1-c)*t))
    (t : ℝ) (p : 0 ≤ t) :
    ‖exp (-t) • F (flow L t B) - F B‖ ≤ -x * exp (-c*t) + x := by
  have e := norm_change p (damped F h) (decay x c) (by
    intro s u
    rw [norm_smul,norm_neg,Real.norm_of_nonneg (exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (g s u.1) (exp_pos _).le).trans
    rw [mul_left_comm,←exp_add,show -s+(1-c)*s = -c*s by ring])
  simpa only [neg_zero,exp_zero,one_smul,flow_zero,ContinuousLinearMap.one_apply,
    mul_zero,mul_one,sub_neg_eq_add] using e

lemma remove_end {x y C : ℝ} (p : 0 ≤ C) (h : ∀ n : ℕ, x ≤ y+C*exp (-(n:ℝ))) : x ≤ y := by
  by_contra! k
  obtain ⟨n,z⟩ := exp_eventually_small (show 0 < C+1 by positivity) zero_lt_one (sub_pos.mpr k)
  have a := z n le_rfl
  rw [neg_one_mul] at a
  linarith [h n,exp_pos (-(n:ℝ))]

theorem estimate (F : Op μ →L[ℝ] E) (h : B - L B = A) (p : 0 ≤ x)
    (c : ℝ) (g : ∀ t : ℝ, 0 ≤ t → ‖F (flow L t A)‖ ≤ x*c*exp ((1-c)*t))
    (u : ∀ t : ℝ, 0 ≤ t → ‖flow L t B‖ ≤ ‖B‖) : ‖F B‖ ≤ x := by
  refine remove_end (show 0 ≤ ‖F‖*‖B‖ by positivity) ?_
  intro n
  have t : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have a := end_bound F h c g n t
  rw [norm_sub_rev] at a
  exact (norm_le_norm_sub_add _ _).trans (add_le_add
    (a.trans (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr p) (exp_pos _).le))) (by
      rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_right ((F.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (u _ t) (norm_nonneg _))) (exp_pos _).le))

end Gibbs.Averaging
