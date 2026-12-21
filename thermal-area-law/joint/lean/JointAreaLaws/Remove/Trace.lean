import JointAreaLaws.Remove.Lift

/-! The partial trace scaled by the inverse square root of spectator dimension is the adjoint of the isometric embedding for the Hilbert-Schmidt norm. -/
noncomputable section
namespace JointAreaLaws.Remove
open Real Finset Gibbs Matrix CkgGap Equiv Rates
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {E : Energy X} {F : Energy Z} {e : Z ≃ X × Y} {z w : ℂ}

def sumOut (e : Z ≃ X × Y) (M : Op Z) : Op X :=
  Matrix.of fun x y => ∑ a : Y,M (e.symm (x,a)) (e.symm (y,a))
def reduce (e : Z ≃ X × Y) (M : Op Z) := (factor Y:ℂ) • sumOut e M
def average (e : Z ≃ X × Y) (M : Op Z) := (Fintype.card Y:ℂ)⁻¹ • sumOut e M

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem sumOut_trace (e : Z ≃ X × Y) (A : Op X) (M : Op Z) :
    trace (onFactor e A * M) = trace (A * sumOut e M) := by
  simp only [trace,diag_apply,Matrix.mul_apply,sumOut,Matrix.of_apply]
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [show (∑ j,A x j * ∑ a,M (e.symm (j,a)) (e.symm (x,a))) =
      ∑ a,∑ j,A x j*M (e.symm (j,a)) (e.symm (x,a)) by simp_rw [Finset.mul_sum];rw [sum_comm]]
  refine sum_congr rfl fun a _ => ?_
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  simp [onFactor_apply,kroneckerMap_apply,Matrix.one_apply]

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem reduce_inner (e : Z ≃ X × Y) (A : Op X) (M : Op Z) :
    matInner A (reduce e M) = matInner (lift e A) M := by
  rw [matInner,matInner,lift_star,lift,reduce,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,sumOut_trace]

omit [Nonempty X] [Nonempty Z] in
theorem contraction (e : Z ≃ X × Y) (M : Op Z) : matHsNorm (reduce e M) ≤ matHsNorm M := by
  have he : matHsNorm (reduce e M)^2 ≤ matHsNorm (reduce e M) * matHsNorm M := by
    conv_lhs => rw [matHsNorm_sq,matHsNormSq,reduce_inner,matInner]
    have h := norm_trace_mul_le_hsNorm (lift e (reduce e M))ᴴ M
    rw [matHsNorm_conjTranspose,lift_norm] at h
    exact (Complex.re_le_norm _).trans h
  nlinarith [matHsNorm_nonneg M]

omit [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem sumOut_lift (e : Z ≃ X × Y) (A : Op X) :
    sumOut e (onFactor e A) = (Fintype.card Y:ℂ) • A := by
  ext x y
  simp [sumOut,onFactor_apply,kroneckerMap_apply]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem sumOut_smul (e : Z ≃ X × Y) (c : ℂ) (M : Op Z) :
    sumOut e (c • M) = c • sumOut e M := by
  ext x y;simp [sumOut,Finset.mul_sum]

omit [Nonempty X] [Nonempty Z] in
theorem reduce_lift (e : Z ≃ X × Y) (A : Op X) : reduce e (lift e A) = A := by
  rw [reduce,lift,sumOut_smul,sumOut_lift,smul_smul,smul_smul,factor_c,one_smul]

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Nonempty X] [Nonempty Y] [Nonempty Z] in
theorem reduce_sub (e : Z ≃ X × Y) (M N : Op Z) :
    reduce e (M-N) = reduce e M - reduce e N := by
  have he : sumOut e (M-N) = sumOut e M - sumOut e N := by
    ext x y;simp [sumOut,sum_sub_distrib]
  rw [reduce,reduce,reduce,he,smul_sub]

theorem reduce_normed (h : F.mat = onFactor e E.mat) (M : Op Z) :
    reduce e (normed F M) = normed E (average e M) := by
  have ht : (factor Y:ℂ)*factor Y = (Fintype.card Y:ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (factor_c Y)
  rw [reduce,normed,normed,average,sumOut_smul,smul_smul,smul_smul,scale h,
    Complex.ofReal_mul,← ht,mul_left_comm]

theorem transfer (h : F.mat = onFactor e E.mat) (M : Op Z) (A : Op X) :
    matHsNorm (normed E (average e M)-A) ≤ matHsNorm (normed F M-lift e A) := by
  have he := contraction e (normed F M-lift e A)
  rwa [reduce_sub,reduce_lift,reduce_normed h] at he


end JointAreaLaws.Remove
