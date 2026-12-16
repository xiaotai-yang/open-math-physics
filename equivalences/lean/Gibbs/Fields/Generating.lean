import Gibbs.Continuation.Quotient

/-! # The partition function under a common mismatch penalty -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
def signal (b : α → ι → Bool) (s : α) (i : ι) : ℂ := if b s i then 1 else 0

def term (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (s : α) (z : ℂ) :=
  (wt s:ℂ) * ∏ i ∈ A, (1 + activity z * signal b s i)

def Z (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (z : ℂ) :=
  ∑ s, term wt b A s z

def marked (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (i : ι) (z : ℂ) :=
  ∑ s, term wt b A s z * signal b s i

def step (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (i : ι) (z : ℂ) :=
  Z wt b (insert i A) z / Z wt b A z

omit [Fintype α] in
lemma add_term (h : i ∉ A) (s : α) :
    term wt b (insert i A) s z = term wt b A s z *
      (1 + activity z * signal b s i) := by
  rw [term,prod_insert h,term]
  ring

lemma add_site (h : i ∉ A) :
    Z wt b (insert i A) z = Z wt b A z + activity z * marked wt b A i z := by
  unfold Z marked
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [add_term h]
  ring

lemma diff (wt : α → ℝ) (b : α → ι → Bool) (A : Finset ι) (z : ℂ) :
    DifferentiableAt ℂ (Z wt b A) z := by
  unfold Z term activity
  fun_prop

end Gibbs.Fields
