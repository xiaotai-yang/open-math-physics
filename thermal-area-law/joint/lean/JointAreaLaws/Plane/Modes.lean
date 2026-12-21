import JointAreaLaws.Plane.KMS

/-! Reduce one string expectation and its resolvents to one-particle
matrix entries. No formula for entropies of Gaussian states is needed. -/
noncomputable section
namespace JointAreaLaws.Plane
open Matrix Gibbs Real Finset
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]

def kernel (H : Energy I) (f : ℝ → ℂ) (i j : I) :=
  ∑ a, f (H.E a) * (H.U i a * H.Uᴴ a j)

theorem eigen_right (H : Energy I) (i a : I) :
    ∑ j, H.mat i j * H.U j a = H.U i a * (H.E a:ℂ) := by
  rw [← Matrix.mul_apply,Energy.mat,Matrix.mul_assoc _ H.Uᴴ, H.star_mul_U,mul_one,mul_diagonal]

theorem eigen_left (H : Energy I) (a j : I) :
    ∑ i,H.Uᴴ a i * H.mat i j = (H.E a:ℂ) * H.Uᴴ a j := by
  rw [← Matrix.mul_apply,Energy.mat,← Matrix.mul_assoc,← Matrix.mul_assoc,H.star_mul_U,one_mul,
    diagonal_mul]

theorem kernel_one (H : Energy I) (i j : I) :
    ∑ a,H.U i a * H.Uᴴ a j = if i = j then 1 else 0 := by
  rw [← Matrix.mul_apply,H.U_mul_star,Matrix.one_apply]

theorem green (H : Energy I) {ν : ℝ} (hν : ν ≠ 0) (i j : I) :
    (H.mat *ᵥ (fun b => kernel H (pole ν) b j)) i =
    (if i = j then 1 else 0) + Complex.I * ν * kernel H (pole ν) i j := by
  unfold kernel
  simp only [mulVec,dotProduct,mul_sum]
  rw [sum_comm,← kernel_one H,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  have ht : (H.E a:ℂ) - Complex.I * ν ≠ 0 := by
    intro he;have hh := congrArg Complex.im he; simp [hν] at hh
  simp only [mul_left_comm (H.mat i _) (pole ν _),← mul_assoc (H.mat i _) (H.U _ _),
    ← mul_sum,← sum_mul,eigen_right]
  unfold pole
  field_simp
  ring

def mode (H : Energy I) (D : I → Op X) (a : I) := ∑ j, H.Uᴴ a j • D j

omit [Fintype X] [DecidableEq X] in
theorem mode_sum (H : Energy I) (D : I → Op X) (i : I) :
    ∑ a,H.U i a • mode H D a = D i := by
  simp only [mode,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,kernel_one,ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,if_true]

theorem mode_comm (E : Energy X) (H : Energy I) (D : I → Op X)
    (h : ∀ j, E.mat*D j-D j*E.mat = ∑ k, H.mat j k • D k) (a : I) :
    E.mat*mode H D a - mode H D a*E.mat = (H.E a:ℂ) • mode H D a := by
  simp only [mode,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← sum_sub_distrib,← smul_sub,h,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [← Finset.sum_smul,eigen_left]

theorem mode_anticomm (H : Energy I) (D : I → Op X) (j : I)
    (h : ∀ i,D i*D j+D j*D i = if i = j then (2:ℂ) • (1:Op X) else 0) (a : I) :
    mode H D a*D j + D j*mode H D a = (2*H.Uᴴ a j) • (1:Op X) := by
  simp only [mode,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_add_distrib,← smul_add,h,smul_ite,smul_zero,sum_ite_eq',mem_univ,if_true,smul_smul]
  rw [mul_comm]

theorem mode_correlation [Nonempty X] (E : Energy X) (H : Energy I) (D : I → Op X)
    (i j : I) (h : ∀ l, E.mat*D l-D l*E.mat = ∑ k, H.mat l k • D k)
    (h' : ∀ l,D l*D j+D j*D l = if l = j then (2:ℂ) • (1:Op X) else 0) :
    E.gibbs.mean (D i*D j) = kernel H (fun x => (fermion x:ℂ)) i j := by
  have ha (a) := mode_ratio E (mode_comm E H D h a) (mode_anticomm H D j h' a)
  rw [← mode_sum H D i,Matrix.sum_mul]
  simp only [Matrix.smul_mul, State.mean, Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,
    smul_eq_mul,kernel]
  apply sum_congr rfl
  intro a _
  rw [show (E.gibbs.mat * (mode H D a * D j)).trace = _ from ha a]
  ring

end JointAreaLaws.Plane
