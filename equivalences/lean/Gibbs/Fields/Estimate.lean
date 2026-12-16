import Gibbs.Fields.Accumulation

/-! # Matching orders and a uniform complex neighborhood constrain the real partition ratio -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
theorem Comparison.ratio (u : 0 ≤ K) (p : 0 < δ) (v : Comparison K δ C q)
    (a : 0 < m) (e : Same wt b c m) (s : Protected wt b K δ) (t : Protected wt c K δ)
    (h : ∀ i, 0 < wt i) (l : 0 ≤ C) (j : 0 ≤ q)
    (r : 2*(A.card:ℝ)*(C*q^m / Real.exp (-K)) ≤ 1) :
    prob wt b A (Real.exp (-K)) ≤ 2*prob wt c A (Real.exp (-K)) := by
  let f (x : α → ι → Bool) (S : Finset ι) := ‖Z wt x S K‖
  let ε := C*q^m / Real.exp (-K)
  have k : 0 ≤ ε := by unfold ε;positivity
  have y : f b ∅ = f c ∅ := by simp [f,Z,term]
  have d : ∀ A, 0 ≤ f c A := fun A => norm_nonneg _
  have m' : f b A ≤ f c A * (1+2*(A.card:ℝ)*ε) := by
    apply accumulate k y d _ r
    intro S i o
    have x := s.base S (target u p)
    have z := t.base S (target u p)
    exact ⟨_,_,norm_nonneg _,actual x i,actual z i,
      relative (Real.exp_pos _) (enough u h o z) (v a e s t S i o)⟩
  rw [← Z_real h,← Z_real h,mul_comm]
  apply m'.trans
  exact mul_le_mul_of_nonneg_left (by unfold ε;linarith) (d A)

end Gibbs.Fields
