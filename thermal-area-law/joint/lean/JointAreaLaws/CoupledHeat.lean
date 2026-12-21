import JointAreaLaws.LowerSpectrum

/-!
Hold the complex exterior temperature z fixed and vary the coupling w of
the positive perturbation E-K. Normalization is relative to K. The estimate
on the full half-plane costs one, even if the perturbation is very large.
-/
noncomputable section
namespace JointAreaLaws
open Matrix Gibbs Real CkgGap Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology

theorem sx_pow {ι : Type} [Fintype ι] [DecidableEq ι] {X : Op ι}
    {x b : ℝ} (hx : 0 ≤ x) (h : sx x X ≤ exp b) (n : ℕ) (hn : 0 < n)
    (h1 : n*x ≤ 1) : sx (n*x) (X^n) ≤ exp (n*b) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n; simpa
    rw [Nat.cast_succ,add_mul,one_mul] at h1
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ,add_mul,one_mul,exp_add]
    exact (sx_mul (by positivity) hx h1 _ _).trans (mul_le_mul
      (ih (by omega) (by linarith)) h (sx_nonneg _ _) (exp_pos _).le)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def coupledGen (E K : Energy ι) (z w : ℂ) : Op ι :=
  (-z) • K.mat + (-w) • (E.mat-K.mat)

def coupled (E K : Energy ι) (z w : ℂ) :=
  Complex.exp (-(log K.Z*z)) • NormedSpace.exp (coupledGen E K z w)

theorem coupled_same (E K : Energy ι) (z : ℂ) :
    cp E.gibbs z = Complex.exp ((log K.Z - log E.Z : ℝ)*z) • coupled E K z z := by
  have he : coupledGen E K z z = (-z) • E.mat := by
    rw [coupledGen,← smul_add,add_sub_cancel]
  rw [cp_from_heat,coupled,he,smul_smul,← Complex.exp_add,Complex.ofReal_sub,heat]
  congr 2
  ring

omit [Nonempty ι] in
theorem coupled_diff (E K : Energy ι) (z : ℂ) : Entire (coupled E K z) := by
  have hd : Differentiable ℂ (coupledGen E K z) := by
    unfold coupledGen; fun_prop
  have he : Differentiable ℂ (fun w => NormedSpace.exp (coupledGen E K z w)) :=
    fun w => (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp w (hd w)
  intro i j
  let l : Op ι →ₗ[ℂ] ℂ :=
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h := (LinearMap.toContinuousLinearMap l).differentiable.comp he
  exact (differentiable_const _).mul h

theorem coupled_step (E K : Energy ι) (z w : ℂ) (hk : K.mat ≤ E.mat)
    (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hw : 0 ≤ w.re) :
    ∃ F : ℝ → Op ι, F 0 = 1 ∧ HasDerivAt F (coupledGen E K z w) 0 ∧
    ∀ n : ℕ, 0 < n → sx z.re ((F (n:ℝ)⁻¹)^n) ≤ exp (log K.Z*z.re) := by
  refine ⟨fun t => heat K (t*z) * heat (difference E K) (t*w),by simp,?_,?_⟩
  · simpa only [Complex.ofReal_zero,zero_mul,heat_zero,one_mul,mul_one,difference_mat,coupledGen]
      using (heat_derivative K z).mul (heat_derivative (difference E K) w)
  intro n hn
  let t := ((↑((n:ℝ)⁻¹)):ℂ)
  have ht (a : ℂ) : (t*a).re = a.re/n := by
    simp [t,div_eq_mul_inv,mul_comm]
    left; field_simp
  have hp : 0 ≤ z.re/n := by positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha := heat_bound K (z := t*z) (by rw [ht]; exact hp)
  rw [ht] at ha
  have hb := heat_contraction E K hk (t*w) (by rw [ht]; positivity)
  have hi := sx_mul hp (le_refl 0) (by rw [add_zero];exact (div_le_self hz hn').trans hz')
    (heat K (t*z)) (heat (difference E K) (t*w))
  rw [add_zero,sx_zero] at hi
  have he := hi.trans ((mul_le_of_le_one_right (sx_nonneg _ _) hb).trans ha)
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have h := sx_pow hp he n hn (by rwa [mul_div_cancel₀ _ hn0])
  rw [mul_div_cancel₀ _ hn0,← mul_div_assoc,mul_div_cancel₀ _ hn0] at h
  exact h

theorem coupled_pair (E K : Energy ι) (z w : ℂ) (hk : K.mat ≤ E.mat)
    (hz : 0 ≤ z.re) (hz' : z.re ≤ 1) (hw : 0 ≤ w.re) (L : Op ι)
    (hL : unitBall (1-z.re) L) : ‖trace (L * coupled E K z w)‖ ≤ 1 := by
  obtain ⟨F,h0,hd,hf⟩ := coupled_step E K z w hk hz hz' hw
  have hc : Continuous (fun X : Op ι => ‖trace (L * X)‖) :=
    (continuous_const.mul continuous_id).matrix_trace.norm
  have h : ‖trace (L * NormedSpace.exp (coupledGen E K z w))‖ ≤ exp (log K.Z*z.re) := by
    apply le_of_tendsto ((hc.tendsto _).comp (product_formula h0 hd))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (trace_pair_le hz hz' L _).trans ((mul_le_of_le_one_left (sx_nonneg _ _)
      ((unitBall_iff _ _).mp hL)).trans (hf n hn))
  rw [coupled,Matrix.mul_smul,trace_smul,smul_eq_mul,norm_mul,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  simp

end JointAreaLaws
