import ThermalSeparability.Information.Transfer

/-! The derivative of one insertion adds the same real number at every
round, because the map at zero is exactly the identity. -/
noncomputable section
namespace ThermalSeparability.Transfer
open Matrix Gibbs JointAreaLaws CkgGap Real Finset Analysis
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

variable {X M : Type} [Fintype X] [Fintype M] [DecidableEq X] [DecidableEq M]
variable {ξ : State (X × M)} {V : ℂ → Op (X × M)} {σ : State X} {s : ℝ}

def iterate (ξ : State (X × M)) (σ : State X) (V : ℂ → Op (X × M)) (n : ℕ) (z : ℂ) :=
  (step ξ σ V z)^[n] 1

def value (ξ : State (X × M)) (σ : State X) (V : ℂ → Op (X × M)) (n : ℕ) (z : ℂ) :=
  (right ξ).mean (iterate ξ σ V n z)

theorem recurrence (ξ : State (X × M)) (σ : State X)
    (V : ℂ → Op (X × M)) (n : ℕ) (z : ℂ) :
    iterate ξ σ V (n+1) z = step ξ σ V z (iterate ξ σ V n z) := Function.iterate_succ_apply' _ _ _

theorem step_zero (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s) (B : Op M) :
    step ξ σ V 0 B = B := by
  rw [step,sub_zero,zero_sub,cp_one,cp_full _ hs,hv.start,mul_one,← snd_eq,ptr_right,
    ← right_mat,← Matrix.mul_assoc,cp_inverse_l (faithful_right h),one_mul]

theorem iterate_zero (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s) (n : ℕ) :
    iterate ξ σ V n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recurrence,step_zero h hs hv,ih]

theorem ptr_deriv {F : ℂ → Op (X × M)} {A : Op (X × M)} {z : ℂ} (h : HasDerivAt F A z) :
    HasDerivAt (fun w => matPtrace1 (F w)) (matPtrace1 A) z :=
  (LinearMap.toContinuousLinearMap (ptr X M)).hasFDerivAt.comp_hasDerivAt z h

theorem iterate_diff (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s) (n : ℕ) :
    Differentiable ℂ (iterate ξ σ V n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    intro z
    have h₀ := (cp_deriv (faithful_right h) (z-1)).scomp z ((hasDerivAt_id' z).sub_const 1)
    have h₁ := (cp_deriv h (1-z)).scomp z ((hasDerivAt_id' z).const_sub 1)
    have h₂ := (alg_deriv (fstOp X M) (cp_deriv hs z)).fun_mul
      (alg_deriv (sndOp X M) (ih z).hasDerivAt)
    have hh := h₀.fun_mul (ptr_deriv ((h₁.fun_mul h₂).fun_mul (hv.diff z).hasDerivAt))
    simp only [Function.comp_def,fst_snd] at hh
    simp_rw [show iterate ξ σ V (n+1) = _ from funext (recurrence ξ σ V n)]
    exact hh.differentiableAt

def increment (ξ : State (X × M)) (σ : State X) (s : ℝ) : ℂ :=
  (left ξ).mean (σ.eval log) + ((S ξ - S (right ξ) - s : ℝ) : ℂ)

theorem step_slope (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s)
    {B : ℂ → Op M} (hB : B 0 = 1) {Y : Op M} (hy : HasDerivAt B Y 0) :
    ∃ Z, HasDerivAt (fun z => step ξ σ V z (B z)) Z 0 ∧
      (right ξ).mean Z = increment ξ σ s + (right ξ).mean Y := by
  let μ := right ξ
  have hm := faithful_right h
  have h₀ : HasDerivAt (fun z => cp μ (z-1)) (cp μ (-1)*μ.eval log) 0 := by
    simpa only [zero_sub,one_smul] using (cp_deriv hm ((0:ℂ)-1)).scomp 0
      ((hasDerivAt_id' (0:ℂ)).sub_const 1)
  have h₁ : HasDerivAt (fun z => cp ξ (1-z)) (-(ξ.mat*ξ.eval log)) 0 := by
    simpa only [sub_zero,cp_one,neg_smul,one_smul] using
      (cp_deriv h (1-0)).scomp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_sub 1)
  have h₂ : HasDerivAt (fun z => cp σ z ⊗ₖ B z)
      (fstOp X M (σ.eval log) + sndOp X M Y) 0 := by
    have hg := (alg_deriv (fstOp X M) (cp_origin hs)).fun_mul (alg_deriv (sndOp X M) hy)
    simpa only [fst_snd,hB,cp_full _ hs,map_one,mul_one,one_mul] using hg
  obtain ⟨T,ht,he⟩ := hv.slope
  have hd := h₀.fun_mul (ptr_deriv ((h₁.fun_mul h₂).fun_mul ht))
  simp only [hB,hv.start,zero_sub,sub_zero,cp_one,cp_full _ hs,one_kronecker_one,
    mul_one,←right_mat] at hd
  refine ⟨_,hd,?_⟩
  change μ.mean (cp μ (-1)*μ.eval log * μ.mat + cp μ (-1) * matPtrace1 _) = _
  rw [State.mean, Matrix.mul_add,←Matrix.mul_assoc,←Matrix.mul_assoc,
    cp_inverse_r hm,one_mul,← Matrix.mul_assoc,cp_inverse_r hm,one_mul,trace_add,trace_mul_comm,
    trace_matPtrace1, Matrix.mul_add, trace_add,trace_add, trace_neg, trace_add]
  change μ.mean (μ.eval log) + (-(ξ.mean (ξ.eval log)) +
    (ξ.mean (fstOp X M (σ.eval log)) + ξ.mean (sndOp X M Y)) + ξ.mean T) = _
  rw [mean_log,mean_log,mean_fst,mean_snd,he,increment,Complex.ofReal_sub,Complex.ofReal_sub]
  unfold μ
  ring

theorem iterate_slope (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s) (n : ℕ) :
    ∃ Z, HasDerivAt (iterate ξ σ V n) Z 0 ∧ (right ξ).mean Z = n * increment ξ σ s := by
  induction n with
  | zero => exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ n ih =>
    obtain ⟨Y,hY,he⟩ := ih
    obtain ⟨Z,hZ,hz⟩ := step_slope h hs hv (iterate_zero h hs hv n) hY
    rw [show iterate ξ σ V (n+1) = _ from funext (recurrence ξ σ V n)]
    exact ⟨Z,hZ,by rw [hz,he,Nat.cast_succ];ring⟩

theorem value_slope (h : ξ.Faithful) (hs : σ.Faithful) (hv : PowerPath ξ V s) (n : ℕ) :
    HasDerivAt (value ξ σ V n) (n * increment ξ σ s) 0 := by
  obtain ⟨Z,hz,he⟩ := iterate_slope h hs hv n
  rw [← he]
  exact (right ξ).meanMap.hasFDerivAt.comp_hasDerivAt 0 hz

end ThermalSeparability.Transfer
