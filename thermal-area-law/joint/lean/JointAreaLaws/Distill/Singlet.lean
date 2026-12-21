import JointAreaLaws.Distill.Recovery

/-! The antisymmetric subspace of a two-qubit pair consists of one
singlet. The energy of a signed swap measures its failure weight,
including entanglement with all other qubits. -/
noncomputable section
namespace JointAreaLaws.Distill
open Lower Finset Real
open scoped BigOperators
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

variable {I : Type} [Fintype I] [DecidableEq I]

def swapBit (j : I) (z : Label I) : Label I :=
  (Function.update z.1 j (z.2 j),Function.update z.2 j (z.1 j))

omit [Fintype I] in
@[simp] theorem swapBit_twice (j : I) (z : Label I) : swapBit j (swapBit j z) = z := by
  simp [swapBit]

omit [Fintype I] in
theorem swap_same (j : I) (z : Label I) (h : z.1 j = z.2 j) : swapBit j z = z := by
  have h₁ : Function.update z.1 j (z.2 j) = z.1 := by rw [← h]; simp
  have h₂ : Function.update z.2 j (z.1 j) = z.2 := by rw [h]; simp
  rw [swapBit,h₁,h₂]

omit [Fintype I] in
theorem swap_sum (j : I) (z : Label I) :
    (swapBit j z).1 + (swapBit j z).2 = z.1 + z.2 := by
  funext i
  by_cases h : i=j <;> simp [swapBit,h,add_comm]

omit [Fintype I] in
theorem swap_x (j : I) (z : Label I) (h : z.1 j + z.2 j = 1) :
    (swapBit j z).1 = z.1 + delta j := by
  funext i
  by_cases hi : i=j
  · subst i
    simp only [swapBit,Function.update_self,Pi.add_apply,delta,if_true,← h,← add_assoc,twice,zero_add]
  simp [swapBit,delta,hi]

theorem bell_swap (j : I) (z e : Label I) :
    bell e (swapBit j z) = if clean e j then -bell e z else bell e z := by
  simp only [bell,swap_sum]
  by_cases h : z.1+z.2=e.1
  · simp only [h,if_true]
    have hh : z.1 j+z.2 j=e.1 j := congrFun h j
    rcases binary (e.1 j) with hu|hu
    · have ht : z.1 j = z.2 j := by
        have := hh.trans hu
        rcases binary (z.1 j) with a|a <;> rcases binary (z.2 j) with b|b <;>
          simp_all
      rw [swap_same _ _ ht];simp [clean,hu]
    rw [swap_x _ _ (hh.trans hu),chi_add',chi_delta]
    rcases binary (e.2 j) with hv|hv <;> simp [clean,hu,hv]
  simp [h]

def symmetric (j : I) (v : Wave I) := v + v ∘ swapBit j

theorem br_swap (j : I) (v : Wave I) (e : Label I) :
    br (bell e) (symmetric j v) = if clean e j then 0 else 2 * br (bell e) v := by
  let p := (show Function.Involutive (swapBit j) from swapBit_twice _).toPerm _
  rw [symmetric,br_add]
  have h : br (bell e) (v ∘ swapBit j) =
      ∑ z,star (bell e (swapBit j z)) * v z := by
    rw [br,← Equiv.sum_comp p (fun z => star (bell e z)*(v ∘ swapBit j) z)]
    exact sum_congr rfl fun z _ => by
      change star (bell e (swapBit j z)) * v (swapBit j (swapBit j z)) = _
      rw [swapBit_twice]
  rw [h]
  by_cases he : clean e j
  · simp only [bell_swap,he,if_true,star_neg,neg_mul,sum_neg_distrib,br,add_neg_cancel]
  simp only [bell_swap,he,if_false,br,two_mul]

theorem symm_prob (j : I) (v : Wave I) (e : Label I) :
    prob (symmetric j v) e = 4*(if clean e j then 0 else prob v e) := by
  rw [prob,br_swap]
  split
  · simp
  rw [prob,norm_mul,mul_pow]
  norm_num
  ring

theorem mistakes_mass (S : Finset I) (v : Wave I) :
    4 * (∑ e, prob v e * (mistakes S e:ℝ)) = ∑ j ∈ S,mass (symmetric j v) := by
  have he (e : Label I) : (mistakes S e:ℝ) = ∑ j ∈ S,if clean e j then (0:ℝ) else 1 := by
    rw [mistakes,← sum_boole];simp
  simp only [he,mul_sum,mul_ite,mul_zero,mul_one]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← prob_sum]; simp only [symm_prob,mul_ite,mul_zero]

theorem gain_branch (S : Finset I) (v : Wave I) :
    ∑ e,prob v e * yieldScore S e =
      S.card * mass v - 524288 * ∑ j ∈ S,mass (symmetric j v) := by
  simp only [yieldScore,mul_sub,mul_left_comm (prob _ _) (2097152:ℝ),sum_sub_distrib,
    ← sum_mul,← mul_sum,prob_sum,← mistakes_mass]
  ring

end JointAreaLaws.Distill
