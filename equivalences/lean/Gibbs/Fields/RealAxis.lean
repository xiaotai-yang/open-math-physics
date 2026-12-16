import Gibbs.Fields.StepBound

/-! # On the real axis each extra mismatch costs exactly the Boltzmann factor -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
def prob (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (p : ℝ) :=
  ∑ s, wt s * p ^ (A.filter fun i => b s i).card

omit [Fintype α] in
lemma scalar (b : α → ι → Bool) (i : ι) (s : α) (z : ℂ) :
    1 + activity z * signal b s i = if b s i then Complex.exp (-z) else 1 := by
  cases e : b s i <;> simp [activity,signal,e]

lemma Z_real (h : ∀ s, 0 < wt s) (b : α → ι → Bool) (A : Finset ι) (K : ℝ) :
    ‖Z wt b A K‖ = prob wt b A (Real.exp (-K)) := by
  have e : Z wt b A K = (prob wt b A (Real.exp (-K)):ℂ) := by
    rw [Z,prob,Complex.ofReal_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [term,scalar,prod_ite,prod_const,one_pow,mul_one,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_exp,Complex.ofReal_neg]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun s _ => mul_nonneg (h s).le (pow_nonneg (Real.exp_pos _).le _)

lemma prob_add (h : ∀ s, 0 < wt s) (b : α → ι → Bool) (r : i ∉ A)
    (l : 0 < p) (u : p ≤ 1) : p * prob wt b A p ≤ prob wt b (insert i A) p := by
  rw [prob,prob,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun e => r (mem_filter.mp e).1),pow_succ]
    exact le_of_eq (by ring)
  exact mul_le_of_le_one_left (mul_nonneg (h s).le (pow_nonneg l.le _)) u

end Gibbs.Fields
