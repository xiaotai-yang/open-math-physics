import JointAreaLaws.Decode.Blocks
import JointAreaLaws.Lower.Test

/-! The cost of reading f is controlled by a *conditional* partition
sum. The reference on the input need not commute with the outcome. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset CkgGap Lower
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

variable {X Y Q : Type} [Fintype X] [Fintype Y] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Q]

theorem section_pd {M : Op (Q × Y)} (h : M.PosDef) (q : Q) : (sectionAt M q).PosDef := by
  let V : Matrix (Q × Y) Y ℂ := Matrix.of fun p y => if p = (q,y) then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    simp [V,Matrix.mul_apply,conjTranspose_apply,apply_ite (star : ℂ → ℂ),one_apply,eq_comm]
  have he : Vᴴ*M*V = sectionAt M q := by
    ext i j
    simp [V,Matrix.mul_apply,conjTranspose_apply,apply_ite (star : ℂ → ℂ),ite_mul,mul_ite,sectionAt]
  exact he ▸ posDef_conj_isometry h hV

omit [Fintype Q] [DecidableEq Q] in
theorem block_log {M : Q → Op Y} (h : ∀ i,(M i).PosDef) (f : X → Q) (p : X → ℝ) :
    hermFn (block_hermitian (fun i => (posDef_smul_real (h (f i)) (exp_pos (-p i))).1)) log =
    block ((fun i => hermFn (h i).1 log) ∘ f) -
      diagonal (fun i => (p i:ℂ)) ⊗ₖ (1:Op Y) := by
  rw [block_function (fun i => (posDef_smul_real (h (f i)) (exp_pos (-p i))).1)]
  ext ⟨i,y⟩ ⟨j,z⟩
  simp only [block_entry,hermFn_log_smul_pos (h (f i)) (exp_pos (-p i)),log_exp,Matrix.add_apply,Matrix.sub_apply,
    Complex.ofReal_neg,kroneckerMap_apply,diagonal_apply,Matrix.smul_apply,smul_eq_mul,
    Function.comp_apply]
  by_cases e : i = j <;> simp [e,sub_eq_add_neg]

variable (f : X → Q) (ρ : State (X × Y))

theorem log_read {h : (read f ρ).mat.PosDef} :
    (read f ρ).eval log =
      block (fun q => hermFn (section_pd h q).1 log) := by
  rw [spectral_eval,hermFn_congr _ (block_hermitian (fun i => (section_pd h i).1))
    (read_blocks _ _) log,block_function]

def kernel (K : Op X) (p : X → ℝ) (x : X) :=
  exp (-p x) * (NormedSpace.exp (-K) x x).re

omit [Fintype Q] [DecidableEq Q] in
theorem trace_block (M : Q → Op Y) (h : ∀ q,(M q).PosDef) (p : X → ℝ) (K : Op X) :
    (block (fun i => (exp (-p i):ℂ) • M (f i)) *
      (NormedSpace.exp (-K) ⊗ₖ (1:Op Y))).trace.re =
      ∑ i, kernel K p i * (M (f i)).trace.re := by
  have h₁ : (block (fun i => (exp (-p i):ℂ) • M (f i)) *
      (NormedSpace.exp (-K) ⊗ₖ (1:Op Y))).trace =
      ∑ i, ((exp (-p i):ℂ)*NormedSpace.exp (-K) i i) * (M (f i)).trace := by
    rw [Matrix.trace,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [Matrix.trace,mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,block_entry,
      kroneckerMap_apply,one_apply,ite_mul,mul_ite,mul_one,zero_mul,mul_zero,sum_ite_eq',
      mem_univ,if_true,sum_ite_eq,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [h₁,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  have him := (Complex.nonneg_iff.mp (h (f i)).posSemidef.trace_nonneg).2
  rw [Complex.mul_re,Complex.mul_re,← him,Complex.ofReal_im,Complex.ofReal_re]
  simp [kernel]

theorem log_test_bound (p : X → ℝ) (K : Op X) {α : ℝ}
    (h : ∀ q, ∑ x with f x = q,kernel K p x ≤ exp α) :
    (∑ x, kernel K p x * (sectionAt (read f ρ).mat (f x)).trace.re) ≤ exp α := by
  have hp (q) : 0 ≤ (sectionAt (read f ρ).mat q).trace.re :=
    (Complex.nonneg_iff.mp (((read f ρ).psd.submatrix (Prod.mk q)).trace_nonneg)).1
  have ht : ∑ q,(sectionAt (read f ρ).mat q).trace.re = 1 := by
    rw [← Complex.re_sum]
    have e : ∑ q,(sectionAt (read f ρ).mat q).trace = (read f ρ).mat.trace :=
      (Fintype.sum_prod_type (fun x => (read f ρ).mat x x)).symm
    rw [e,State.trace_mat,Complex.one_re]
  conv_rhs => rw [← mul_one (exp α),← ht]
  rw [mul_sum,← sum_fiberwise univ f]
  refine sum_le_sum fun q _ => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (h q) (hp q))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2])

end JointAreaLaws.Decode
