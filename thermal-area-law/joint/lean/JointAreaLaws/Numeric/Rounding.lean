import JointAreaLaws.Numeric.Tests

/-! Local absolute error and relative rounding after a matrix multiplication. Each charge is quadratic in the virtual dimension. -/
noncomputable section
namespace JointAreaLaws.Numeric
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Port
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {L R : List (Source J)} {M N U : Op J} {x y C Z η : ℝ} {i j : J}

omit [Nonempty J] in
theorem sandwich_eq (a b i j : J) (M : Op J) :
    Matrix.single a i 1 * M * Matrix.single j b 1 = M i j • Matrix.single a b 1 := by
  ext u v
  by_cases hv : v = b
  · subst v;rw [mul_single_apply_same]
    by_cases hu : u = a
    · subst u;simp
    rw [single_mul_apply_of_ne _ _ _ _ _ hu];simp [Ne.symm hu]
  rw [mul_single_apply_of_ne _ _ _ _ _ hv];simp [Ne.symm hv]

omit [Nonempty J] in
theorem by_entry (f : Op J →ₗ[ℂ] ℂ) (he : 0 ≤ η)
    (hU : ∀ a b,‖U a b‖ ≤ η * ‖M i j‖)
    (hm : ∀ a b, ‖f (Matrix.single a i 1 * M * Matrix.single j b 1)‖ ≤ Z) :
    ‖f U‖ ≤ (Fintype.card J:ℝ)^2*η*Z := by
  have ht (a b) : ‖f (Matrix.single a b (U a b))‖ ≤ η*Z := by
    have hv := hm a b
    rw [sandwich_eq,map_smul,smul_eq_mul,norm_mul] at hv
    rw [show Matrix.single a b (U a b) = U a b • Matrix.single a b 1 by simp,
      map_smul,smul_eq_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_right (hU _ _) (norm_nonneg _)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hv he)
  rw [matrix_eq_sum_single U]
  simp only [map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun b _ => ht a b)).trans_eq ?_)
  simp only [sum_const,card_univ,nsmul_eq_mul];ring

def charge (J : Type) [Fintype J] (C η : ℝ) := (Fintype.card J:ℝ)^2 * η * C^2

omit [Nonempty J] in
theorem input (A : Source J) (he : 0 ≤ η) (h : ∀ a b,
    ‖(M-A.matrix) a b‖ ≤ η*‖A.raw i j‖) :
    Close [A] M C (charge J C η) := by
  intro f Z hz ht
  rw [show usual [A] = A.matrix by simp [usual]]
  apply (by_entry f he h (fun a b => ht _ _ (fixed A a i j b))).trans
  have hu := mul_le_mul_of_nonneg_right
    (show charge J C η ≤ exp (charge J C η)-1 by linarith [add_one_le_exp (charge J C η)]) hz
  rw [← mul_assoc _ (C^2)];exact hu

theorem Close.round (h : Close L M C x) (hn : L ≠ []) (he : 0 ≤ η)
    (hm : ∀ a b,‖(N-M) a b‖ ≤ η*‖M i j‖) :
    Close L N C (x + charge J C η) := by
  intro f Z hz ht
  have hu (a b : J) : ‖f (Matrix.single a i 1 * M * Matrix.single j b 1)‖ ≤ exp x*(C^2*Z) := by
    let g := (f.comp (LinearMap.mulRight ℂ (Matrix.single j b 1))).comp
      (LinearMap.mulLeft ℂ (Matrix.single a i 1))
    have hg : Test L C g (C^2*Z) := by
      intro V k hv
      exact (ht _ _ (hv.frame hn a i j b)).trans_eq (by rw [pow_add,mul_assoc])
    exact h.bound _ (by positivity) hg
  have hh := (norm_add_le _ _).trans (add_le_add (by_entry f he hm hu) (h _ _ hz ht))
  rw [← map_add,sub_add_sub_cancel] at hh
  refine hh.trans ?_
  rw [exp_add]
  have hc := mul_le_mul_of_nonneg_left (add_one_le_exp (charge J C η))
    (mul_nonneg (exp_pos x).le hz)
  unfold charge at *
  linarith

theorem Close.trace_error {m : ℕ} (hn : 0 < m) (A : Fin m → Source J) (hc : 1 ≤ C) (hz : 0 ≤ Z)
    (hg : Guard (finRotate m) (fun i => (A i).row) (fun i => (A i).raw) C Z)
    (h : Close (List.ofFn A) M C x) :
    ‖trace M - trace (usual (List.ofFn A))‖ ≤ (exp x-1)*Z := by
  rw [← trace_sub]
  exact h tr _ hz (trace_test hn _ hc hz hg)


end JointAreaLaws.Numeric
