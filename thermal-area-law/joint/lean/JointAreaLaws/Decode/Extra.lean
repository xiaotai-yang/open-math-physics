import JointAreaLaws.Decode.ConditionalHeat
import JointAreaLaws.Core.Intertwine

/-! Adding spectator systems to a conditional partition bound, and
moving between computational-basis labels. -/
noncomputable section
namespace JointAreaLaws.Decode
open Matrix Gibbs Real Finset Equiv CkgGap Lower
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
variable {X Y Z Q T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q]
  [Fintype T] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq Q] [DecidableEq T]

def vanish (x : X) (a : ℝ) (y : X) := if y = x then 0 else a
def sparseCost (I : Type) [Fintype I] (x : X) (a : ℝ) (w : I → X) :=
  ∑ i, vanish x a (w i)

theorem component_sum (x : X) (a : ℝ) :
    ∑ y, exp (-vanish x a y) ≤ exp (Fintype.card X * exp (-a)) := by
  have he (y : X) : exp (-vanish x a y) ≤ (if y = x then 1 else 0) + exp (-a) := by
    unfold vanish;split <;> simp [(exp_pos _).le]
  apply (sum_le_sum (fun y _ => he y)).trans
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ x),sum_const,card_univ,nsmul_eq_mul,add_comm]
  exact add_one_le_exp _

theorem sparse_sum (I : Type) [Fintype I] [DecidableEq I] (x : X) (a : ℝ) :
    (∑ w : I → X, exp (-sparseCost I x a w)) ≤
      exp (Fintype.card I * Fintype.card X * exp (-a)) := by
  simp only [sparseCost,← sum_neg_distrib,exp_sum]
  rw [← Fintype.prod_sum (κ := fun _ => X) (fun (_ : I) y => exp (-vanish x a y)),
    prod_const,card_univ,mul_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (component_sum x a) _

omit [DecidableEq X] [DecidableEq Y] in
theorem product_sum {p : X → ℝ} {q : Y → ℝ} {a b : ℝ}
    (hp : ∑ x, exp (-p x) ≤ exp a) (hq : ∑ y,exp (-q y) ≤ exp b) :
    ∑ z : X × Y,exp (-(p z.1 + q z.2)) ≤ exp (a+b) := by
  rw [Fintype.sum_prod_type,exp_add]
  simp only [neg_add,exp_add,← mul_sum,← sum_mul]
  exact mul_le_mul hp hq (sum_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le

theorem exp_factor (e : Z ≃ X × Y) (A : Op X) :
    NormedSpace.exp (-(onFactor e A)) = onFactor e (NormedSpace.exp (-A)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op X)
  letI := NormedAlgebra.restrictScalars ℚ ℂ (Op Z)
  rw [← map_neg]
  exact (NormedSpace.map_exp (onFactor e)
    (onFactor e).toLinearMap.continuous_of_finiteDimensional _).symm

omit [Fintype Q] [Fintype T] in
theorem heat_extra (e : Z ≃ X × Y) (r : T ≃ Q) {f : X → Q}
    {K : Op X} {p : X → ℝ} {a b : ℝ} (h : conditionalHeat f K p a)
    (u : Y → ℝ) (hu : ∑ y,exp (-u y) ≤ exp b) (g : Z → T)
    (he : ∀ z,r (g z) = f (e z).1) :
    conditionalHeat g (onFactor e K) (fun z => p (e z).1 + u (e z).2) (a+b) := by
  refine ⟨embed_hermitian _ h.1,fun t => ?_⟩
  have hv (z) : kernel (onFactor e K) (fun w => p (e w).1 + u (e w).2) z =
      kernel K p (e z).1 * exp (-u (e z).2) := by
    rw [kernel,exp_factor,onFactor_apply,submatrix_apply,kroneckerMap_apply,one_apply_eq,
      mul_one,neg_add,exp_add,kernel];ring
  have hr (z : Z) : g z = t ↔ f (e z).1 = r t := by rw [← he];exact r.injective.eq_iff.symm
  rw [sum_filter,← e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [hv,hr,apply_symm_apply]
  have hs (x : X) (y : Y) : (if f x = r t then kernel K p x*exp (-u y) else 0) =
      (if f x = r t then kernel K p x else 0) * exp (-u y) := by split <;> simp
  simp only [hs,← mul_sum,← sum_mul,← sum_filter]
  rw [exp_add]
  exact mul_le_mul (h.2 _) hu (sum_nonneg fun _ _ => (exp_pos _).le) (exp_pos _).le

omit [DecidableEq X] [DecidableEq Y] in
theorem entry_form (M : Op (X × Y)) (v : X × Y → ℂ) (x : X) (y : Y) :
    (M *ᵥ v) (x,y) = ∑ a,∑ b,M (x,y) (a,b)*v (a,b) :=
  Fintype.sum_prod_type _

omit [DecidableEq X] in
theorem first_form (M : Op X) (v : X × Y → ℂ) :
    form (M ⊗ₖ (1:Op Y)) v = ∑ y,form M (fun x => v (x,y)) := by
  rw [form_pair,Fintype.sum_prod_type,sum_comm]
  simp only [form_pair,entry_form,kroneckerMap_apply,one_apply,mul_ite,ite_mul,
    mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,if_true]
  rfl

omit [DecidableEq Y] in
theorem last_form (M : Op Y) (v : X × Y → ℂ) :
    form ((1:Op X) ⊗ₖ M) v = ∑ x,form M (fun y => v (x,y)) := by
  rw [form_pair,Fintype.sum_prod_type]
  simp only [form_pair,entry_form,kroneckerMap_apply,one_apply,ite_mul,
    one_mul,zero_mul,← ite_sum_zero,sum_ite_eq,mem_univ,if_true]
  rfl

omit [DecidableEq X] [DecidableEq Z] in
theorem renamed_form (e : Z ≃ X) (M : Op X) (v : Z → ℂ) :
    form (M.submatrix e e) v = form M (v ∘ e.symm) := by
  rw [form_pair,form_pair,← Equiv.sum_comp e]
  refine sum_congr rfl fun z _ => ?_
  simp only [Function.comp_apply,Equiv.symm_apply_apply,mulVec,dotProduct,submatrix_apply]
  rw [← Equiv.sum_comp e (fun i => M (e z) i * v (e.symm i))]
  simp

theorem factor_form (e : Z ≃ X × Y) (M : Op X) (v : Z → ℂ) :
    form (onFactor e M) v = ∑ y,form M (fun x => v (e.symm (x,y))) := by
  rw [onFactor_apply,renamed_form,first_form];rfl

end JointAreaLaws.Decode
