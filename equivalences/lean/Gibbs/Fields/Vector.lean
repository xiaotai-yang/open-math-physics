import Gibbs.Fields.Scale

/-! # A spatially varying complex vector of penalties -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
variable [Fintype ι] {v w : ι → ℂ}
def common (A : Finset ι) (z : ℂ) (i : ι) := if i ∈ A then z else 0
def point (i : ι) (z : ℂ) (j : ι) := if j = i then z else 0

def charge (b : α → ι → Bool) (s : α) (v : ι → ℂ) := ∑ i, v i * signal b s i
def value (wt : α → ℝ) (b : α → ι → Bool) (v : ι → ℂ) :=
  ∑ s, (wt s:ℂ) * Complex.exp (-charge b s v)

omit [Fintype α] in
lemma charge_add (b : α → ι → Bool) (s : α) (v w : ι → ℂ) :
    charge b s (v+w) = charge b s v + charge b s w := by
  simp only [charge,Pi.add_apply,add_mul,sum_add_distrib]

omit [Fintype α] in
lemma charge_common (b : α → ι → Bool) (s : α) (A : Finset ι) (z : ℂ) :
    charge b s (common A z) = ∑ i ∈ A, z * signal b s i := by
  simp only [charge,common,ite_mul,zero_mul,← sum_filter]
  simp

omit [Fintype α] in
lemma charge_point (b : α → ι → Bool) (s : α) (i : ι) (z : ℂ) :
    charge b s (point i z) = z * signal b s i := by
  simp [charge,point,ite_mul]

omit [Fintype α] [Fintype ι] in
lemma factor (b : α → ι → Bool) (s : α) (i : ι) (z : ℂ) :
    Complex.exp (-(z * signal b s i)) = 1 + activity z * signal b s i := by
  cases h : b s i <;> simp [signal,h,activity]

end Gibbs.Fields
