import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
A product formula for arbitrary differentiable first-order approximants in
a unital real Banach algebra. Noncommutativity is allowed throughout.
-/
namespace JointAreaLaws
open Filter NormedSpace
open scoped Topology

variable {A : Type} [NormedRing A] [NormOneClass A]

theorem telescoping_pow (a b : A) {r : ℝ} (hr : 1 ≤ r) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (k : ℕ) : ‖a^k - b^k‖ ≤ k * ‖a-b‖ * r^k := by
  have hr' := zero_le_one.trans hr
  induction k with
  | zero => simp
  | succ k ih =>
    have he : a^(k+1) - b^(k+1) = (a^k-b^k)*a + b^k*(a-b) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]
      abel
    rw [he]
    have h := (norm_pow_le b k).trans (pow_le_pow_left₀ (norm_nonneg _) hb k)
    calc
      _ ≤ ‖(a^k-b^k)*a‖ + ‖b^k*(a-b)‖ := norm_add_le _ _
      _ ≤ (k * ‖a-b‖ * r^k) * r + r^(k+1)*‖a-b‖ := by
        apply add_le_add
        · exact (norm_mul_le _ _).trans (mul_le_mul ih ha (norm_nonneg _) (by positivity))
        · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (h.trans (pow_le_pow_right₀ hr (Nat.le_succ _))) (norm_nonneg _))
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

variable [NormedAlgebra ℝ A] [CompleteSpace A]

theorem product_formula {F : ℝ → A} {X : A} (h0 : F 0 = 1) (hd : HasDerivAt F X 0) :
    Tendsto (fun n : ℕ => (F (n:ℝ)⁻¹)^n) atTop (𝓝 (NormedSpace.exp X)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ A
  let G (t : ℝ) := NormedSpace.exp (t • X)
  have hg : HasDerivAt G X 0 := by simpa [G] using hasDerivAt_exp_smul_const X (0:ℝ)
  have hg₀ : G 0 = 1 := by simp [G]
  have slope (f : ℝ → A) (h : HasDerivAt f X 0) (he : f 0 = 1) :
      Tendsto (fun n : ℕ => (n:ℝ) • (f (n:ℝ)⁻¹ - 1)) atTop (𝓝 X) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def,he] using h.tendsto_slope_zero_right.comp ht
  let C := ‖X‖ + 1
  have hc : 0 < C := by unfold C; positivity
  have bound (f : ℝ → A) (h : HasDerivAt f X 0) (he : f 0 = 1) :
      ∀ᶠ n : ℕ in atTop, ‖f (n:ℝ)⁻¹‖ ≤ Real.exp (C/n) := by
    filter_upwards [(slope f h he).norm.eventually (gt_mem_nhds
      (show ‖X‖ < C by unfold C; linarith)), eventually_gt_atTop 0] with n hn hn'
    have np : (0:ℝ) < n := by positivity
    rw [norm_smul, Real.norm_of_nonneg np.le, mul_comm] at hn
    have hle := (lt_div_iff₀ np).mpr hn
    have htri := norm_add_le (f (n:ℝ)⁻¹ - 1) (1:A)
    rw [sub_add_cancel,norm_one] at htri
    exact htri.trans ((add_le_add hle.le le_rfl).trans (Real.add_one_le_exp _))
  have hdiff := ((slope F hd h0).sub (slope G hg hg₀)).norm
  simp only [← smul_sub, sub_sub_sub_cancel_right, sub_self, norm_zero] at hdiff
  have ht := hdiff.mul_const (Real.exp C)
  rw [zero_mul] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [bound F hd h0,bound G hg hg₀,eventually_gt_atTop 0] with n hf hgn hn
  have np : (0:ℝ) < n := by positivity
  have hpow : G (n:ℝ)⁻¹ ^ n = NormedSpace.exp X := by
    unfold G
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ np.ne', one_smul]
  have he := telescoping_pow _ _ (Real.one_le_exp_iff.mpr (by positivity)) hf hgn n
  rw [hpow,← Real.exp_nat_mul,mul_div_cancel₀ C np.ne'] at he
  simpa only [norm_smul,Real.norm_of_nonneg np.le] using he

end JointAreaLaws
