import Gibbs.Fields.Relate

/-! # Uniform zero-freeness of weak vector perturbations supplies all required protections -/
noncomputable section
open Finset Filter Gibbs.Continuation
open scoped Topology Classical
namespace Gibbs.Fields
variable {α ι : Type} [Fintype α] {wt : α → ℝ} {b c : α → ι → Bool}
  {A S : Finset ι} {i : ι} {K δ C B p q : ℝ} {z : ℂ} {m n : ℕ}
variable [Fintype ι] {v w : ι → ℂ}
def Safe (wt : α → ℝ) (b : α → ι → Bool) (K δ : ℝ) :=
  ∀ A : Finset ι, ∀ t : ℝ, 0 ≤ t → t ≤ K → ∀ w : ι → ℂ,
    (∀ j, ‖w j‖ ≤ 2*δ) → value wt b (common A t + w) ≠ 0

lemma Safe.uniform (h : Safe wt b K δ) (p : 0 < δ) : Protected wt b K δ := by
  constructor
  · intro A z g
    obtain ⟨t,a,l,e⟩ := g
    have x := h A t a l (common A (z-t)) (fun j => by
      unfold common
      split
      · linarith
      rw [norm_zero]; linarith)
    rwa [show common A t + common A (z-t) = common A z by
      funext j; simp only [Pi.add_apply,common];split <;> ring, along] at x
  intro A i z u g r
  obtain ⟨t,a,l,e⟩ := g
  have x := h A t a l _ (vector_small A i e r)
  rwa [← add_assoc,show common A t + common A (z-t) = common A z by
    funext j; simp only [Pi.add_apply,common];split <;> ring,plus_one] at x

end Gibbs.Fields
