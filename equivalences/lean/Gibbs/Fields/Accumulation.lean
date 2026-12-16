import Gibbs.Fields.Relative

/-! # Accumulate small relative errors with a linear bound -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
lemma cost_step {x ε : ℝ} (l : 0 ≤ ε) (e : 2*x*ε ≤ 1) :
    (1 + 2*x*ε)*(1+ε) ≤ 1+2*(x+1)*ε := by
  linarith [mul_le_mul_of_nonneg_right e l]

lemma accumulate {f g : Finset ι → ℝ} {ε : ℝ} (l : 0 ≤ ε)
    (z : f ∅ = g ∅) (h : ∀ A, 0 ≤ g A)
    (r : ∀ A i, i ∉ A → ∃ x y : ℝ, 0 ≤ x ∧ f (insert i A) = f A*x ∧
      g (insert i A) = g A*y ∧ x ≤ y*(1+ε))
    (b : 2*(A.card:ℝ)*ε ≤ 1) :
    f A ≤ g A * (1+2*(A.card:ℝ)*ε) := by
  induction A using Finset.induction_on with
  | empty => simp [z]
  | @insert i A a ih =>
    rw [card_insert_of_notMem a,Nat.cast_add,Nat.cast_one] at b ⊢
    have t : 2*(A.card:ℝ)*ε ≤ 1 := by linarith
    obtain ⟨x,y,p,u,v,w⟩ := r A i a
    rw [u]
    apply (mul_le_mul (ih t) w p (mul_nonneg (h A) (by positivity))).trans
    rw [mul_mul_mul_comm,← v]
    exact mul_le_mul_of_nonneg_left (cost_step l t) (h _)

end Gibbs.Fields
