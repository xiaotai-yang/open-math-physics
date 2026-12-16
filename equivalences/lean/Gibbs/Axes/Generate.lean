import Gibbs.Axes.Pinches

/-! # Commuting with single-site tests implies commuting with their full algebra -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}


lemma generate (i : I ⊆ Λ) (c : ∀ z : Λ, z.val ∈ I → ∀ j, Commute B (f (onsite Λ (z,j))))
    {X : Op (Bits Λ)} (h : Supported I X) : Commute B (f X) := by
  induction I using Finset.induction_on generalizing X with
  | empty =>
    obtain ⟨z,rfl⟩ := h.scalar
    rw [map_smul,map_one]
    exact (Commute.one_right B).smul_right _
  | @insert z I m ih =>
    let x : Λ := ⟨z,i (mem_insert_self _ _)⟩
    have u (j) : Commute B (f (slot x j)) := by
      unfold slot
      split
      · exact c x (mem_insert_self _ _) _
      rw [map_one]
      exact Commute.one_right _
    rw [←slots x X,map_sum]
    refine Commute.sum_right _ _ _ fun j _ => ?_
    rw [map_mul]
    exact (u j).mul_right (ih ((subset_insert _ _).trans i)
      (fun t v => c t (mem_insert_of_mem v)) (split_piece (x := x) m j h).1)

lemma signed (f : Op (Bits Λ) →⋆ₐ[ℂ] Op μ) (x y : Λ) (a b : Axis) :
    Commute (f (onsite Λ (x,a))) (f (onsite Λ (y,b))) ∨
    f (onsite Λ (x,a)) * f (onsite Λ (y,b)) = -(f (onsite Λ (y,b)) * f (onsite Λ (x,a))) := by
  rcases site_signed x y a b with h|h
  · exact Or.inl (Commute.map (show Commute _ _ from h) f)
  exact Or.inr (by rw [←map_mul,h,map_neg,map_mul])

end Gibbs.Axes
