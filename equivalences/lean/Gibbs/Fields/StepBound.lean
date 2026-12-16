import Gibbs.Fields.Protection

/-! # The error in a single insertion decays exponentially in the matching order -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
def Comparison (K δ C q : ℝ) :=
  ∀ {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool} {m : ℕ},
    0 < m → Same wt b c m → Protected wt b K δ → Protected wt c K δ →
      ∀ (A : Finset ι) (i : ι), i ∉ A → ‖step wt b A i K - step wt c A i K‖ ≤ C*q^m

theorem comparison (h : 0 ≤ K) (p : 0 < δ) :
    ∃ C q : ℝ, 0 < C ∧ 0 ≤ q ∧ q < 1 ∧ Comparison K δ C q := by
  obtain ⟨B,j,u⟩ := bounded_step p
  obtain ⟨q,x,y,t⟩ := Continuation.uniform h p
  refine ⟨2*B,q,by positivity,x,y,?_⟩
  intro α ι inst wt b c m g e a d A i r
  exact t m g _ _ ((a.step (u K) r).sub (d.step (u K) r))
    (e.ratios A i (a.base _ (origin h p)) (d.base _ (origin h p)))

end Gibbs.Fields
