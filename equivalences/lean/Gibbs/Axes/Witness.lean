import Gibbs.Axes.Pair

/-! # The same approximation works with any untouched auxiliary algebra -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}


def Close {D : Layout d} (u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ)
    (i : I ⊆ Λ) (H : Op μ) (a : ℝ) : Prop :=
  ∃ B : Op μ, (∀ X, Local D i X → Commute B (u X)) ∧ ‖H-B‖ ≤ a

open Patch
abbrev row (Λ : Region d) := leftOp (Bits Λ) (Bits Λ)
abbrev col (Λ : Region d) := rightOp (Bits Λ) (Bits Λ)

theorem witness [Nonempty μ] (u : Op (Rep Λ) →⋆ₐ[ℂ] Op μ) (i : I ⊆ Λ)
    (l : ∀ z : Λ, z.val ∈ I → ∀ j, size H (u (row Λ (onsite Λ (z,j)))) ≤ b)
    (r : ∀ z : Λ, z.val ∈ I → ∀ j, size H (u (col Λ (onsite Λ (z,j)))) ≤ b) :
    Close (D := Layout.data d) u i H (6 * I.card * b) := by
  have t : Together (u.comp (row Λ)) (u.comp (col Λ)) :=
    fun X Y => (lr _ _ X Y).map u
  obtain ⟨B,k,p⟩ := pair t i l r
  refine ⟨B,?_,p⟩
  rintro _ ⟨X,rfl⟩
  change Op (Bits I × Bits I) at X
  change Commute B (u (tensorOp (localOp i) (localOp i) X))
  induction X using tensor_induction with
  | zero => rw [map_zero,map_zero];exact Commute.zero_right _
  | add A D h j => rw [map_add,map_add];exact h.add_right j
  | tensor A D =>
    rw [tensor_test,←Register.left_right,map_mul]
    exact (k _ (Supported.of_local i A)).1.mul_right (k _ (Supported.of_local i D)).2

end Gibbs.Axes
