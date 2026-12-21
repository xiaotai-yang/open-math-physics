import JointAreaLaws.Kernel.Test

/-! The square sum of operator norms controls mixing error. Its product inequality has constant one, even for a large physical block. -/
noncomputable section
namespace JointAreaLaws.Kernel
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Wire
variable {A B C D X : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [Fintype X] [DecidableEq X]
    {M N : Table A B X} {u v : ℝ}

theorem op_le_hs (P : Matrix A B ℂ) : opNorm P ≤ matHsNorm P := by
  rw [opNorm,l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (matHsNorm_nonneg _)
  intro w
  change len (P *ᵥ w.ofLp) ≤ matHsNorm P * len w.ofLp
  rw [← sq_le_sq₀ (len_nn _) (mul_nonneg (matHsNorm_nonneg _) (len_nn _)),mul_pow,len_sq,
    matHsNorm_sq,matHsNormSq_eq_sum,Finset.sum_mul]
  exact sum_le_sum fun i _ => by
    have hu := pair_cauchy (star (P i)) w.ofLp
    rw [pair,star_star,len_star] at hu
    simpa only [mul_pow,len_sq,mass] using pow_le_pow_left₀ (norm_nonneg _) hu 2

def size (M : Table A B X) := √(∑ a,∑ b,‖M a b‖^2)

omit [DecidableEq A] [DecidableEq B] in
theorem size_nn (M : Table A B X) : 0 ≤ size M := sqrt_nonneg _
omit [DecidableEq A] [DecidableEq B] in
theorem size_sq (M : Table A B X) : size M^2 = ∑ a,∑ b,‖M a b‖^2 :=
  sq_sqrt (by positivity)

omit [DecidableEq A] [DecidableEq B] in
theorem cauchy (M N : Table A B X) :
    ∑ a,∑ b,‖M a b‖*‖N a b‖ ≤ size M*size N := by
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun p : A × B => ‖M p.1 p.2‖) (fun p => ‖N p.1 p.2‖)
  rw [← sq_le_sq₀ (by positivity) (mul_nonneg (size_nn _) (size_nn _)),mul_pow,size_sq,size_sq]
  simpa only [Fintype.sum_prod_type] using hh

omit [DecidableEq A] [DecidableEq B] in
theorem size_add (M N : Table A B X) : size (M+N) ≤ size M + size N := by
  apply le_of_sq_le_sq _ (add_nonneg (size_nn _) (size_nn _))
  rw [size_sq,add_sq,size_sq,size_sq]
  apply le_trans _ (add_le_add (add_le_add le_rfl (show 2*(∑ a,∑ b,‖M a b‖*‖N a b‖) ≤
    2*size M*size N by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (cauchy _ _) (by norm_num))) le_rfl)
  simp only [Finset.mul_sum,← sum_add_distrib,Pi.add_apply]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (M a b) (N a b)) 2).trans_eq (by ring)

omit [DecidableEq A] [DecidableEq B] in
theorem size_triangle (M N Q : Table A B X) : size (M-Q) ≤ size (M-N)+size (N-Q) :=
  (congrArg size (sub_add_sub_cancel M N Q)).symm.trans_le (size_add _ _)

omit [DecidableEq A] [DecidableEq B] in
theorem size_join (M : Table A B X) (P : Table C D X) :
    size (join M P) ≤ size M*size P := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _) (size_nn _))
  rw [size_sq,mul_pow,size_sq,size_sq,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine sum_le_sum fun a _ => sum_le_sum fun c _ => sum_le_sum fun b _ => sum_le_sum fun d _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le (M a b) (P c d)) _

omit [DecidableEq A] [DecidableEq B] in
theorem sheet_le (M : Table A B X) (x y : X) : matHsNorm (sheet M x y) ≤ size M := by
  apply le_of_sq_le_sq _ (size_nn _)
  rw [matHsNorm_sq,matHsNormSq_eq_sum,size_sq]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
    pow_le_pow_left₀ (norm_nonneg _) (entry_le_norm (M a b) x y) _

omit [DecidableEq A] [DecidableEq B] in
theorem size_bound (hu : 0 ≤ u) (h : ∀ x y, matHsNorm (sheet M x y) ≤ u) :
    size M ≤ Fintype.card X * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq]
  calc
    _ ≤ ∑ a,∑ b,matHsNorm (M a b)^2 := sum_le_sum fun a _ => sum_le_sum fun b _ =>
      pow_le_pow_left₀ (opNorm_nonneg _) (op_le_hs (M a b)) _
    _ = ∑ x,∑ y,matHsNorm (sheet M x y)^2 := by
      simp only [matHsNorm_sq,matHsNormSq_eq_sum,sheet,of_apply]
      simp_rw [← Fintype.sum_prod_type' (α₁ := A) (α₂ := B)]
      rw [sum_comm];exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _x : X,∑ _y : X,u^2 :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => pow_le_pow_left₀ (matHsNorm_nonneg _) (h x y) _
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul];simp only [sum_const,card_univ,nsmul_eq_mul];ring


end JointAreaLaws.Kernel
