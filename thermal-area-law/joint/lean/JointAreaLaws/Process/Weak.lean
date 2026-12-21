import JointAreaLaws.Process.History

/-! Local interpolation with arbitrary external contractions. The error includes a separate budget for compression of the weak histories. -/
noncomputable section
namespace JointAreaLaws.Process
open Real Finset Gibbs Matrix CkgGap Equiv Lower
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

theorem entire_test {F : ℂ → Op X} (h : Entire F) (f : Op X →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun z => f (F z)) := by
  have e : (fun z => f (F z)) =
      fun z => ∑ i,∑ j, F z i j * f (Matrix.single i j 1) := by
    funext z
    conv => lhs;rw [matrix_eq_sum_single (F z)]
    simp only [map_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [e]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (h i j).mul (differentiable_const _)

def trajectory (I : Type) [Fintype I] (G : Energy X) (t : ℂ) :=
  tensor (fun _ : I => heat G t)

theorem entire_trajectory (G : Energy X) (t : ℂ) (f : Op (I → X) →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun z => f (trajectory I G (t*z))) := by
  refine entire_test (F := fun z => trajectory I G (t*z)) ?_ f
  intro x y
  exact Differentiable.fun_finset_prod (u := univ)
    (f := fun i z => heat G (t*z) (x i) (y i))
    fun i _ => (heat_entire G (x i) (y i)).comp (differentiable_const _ |>.mul differentiable_id)

variable [Nonempty X] {G : Energy X} {t D v a x : ℝ} {z : ℂ} {k : ℕ}

theorem contractive (hG : 0 ≤ G.mat) (hz : 0 ≤ z.re) : ‖heat G z‖ ≤ 1 := by
  obtain ⟨i,hi⟩ := heat_op_at G z
  have he := energy_lower G 0 (by simpa) i
  rw [norm_zero,neg_zero] at he
  exact hi.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) he))

open Sampling

def filterHistory (D : ℝ) (z : ℂ) (k : ℕ) (V : ℕ → Op (I → X)) :=
  ∑ i ∈ range (2*k+1),factor k (2*k) i (image D z) • V i

theorem filtered (hG : 0 ≤ G.mat) (ht : 0 ≤ t) (hD : 0 < D) (hz : 0 < z.re)
    (hk : gap D z*(v+gap D z) ≤ k) (hv : 2*v ≤ k) (hp : 0 < k)
    (V : ℕ → Op (I → X)) (ha : 0 ≤ a)
    (h : ∀ i ≤ 2*k, ∃ P : Op X, Expansion P ((-((t:ℂ)*node D (2*k) i)) • G.mat) x ∧
      Bound history (V i - tensor (fun _ : I => P)) a) :
    Bound history (filterHistory D z k V - trajectory I G (t*z))
      (2^(29*k)*(a + Fintype.card I * (2*x^2) * exp (Fintype.card I*x)) + 2*exp (-v)) := by
  refine sample_perturb (F := fun z => trajectory I G (t*z)) V hD hz hk hv hp
    (entire_trajectory G t) ?_ (by positivity) ?_
  · intro w hw
    exact ⟨_,fun _ => contractive hG (by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact mul_nonneg ht hw.le),rfl⟩
  · intro i hi
    obtain ⟨P,he,hp⟩ := h i hi
    have hh := hp.add (weak_error he)
    rwa [sub_add_sub_cancel] at hh


end JointAreaLaws.Process
