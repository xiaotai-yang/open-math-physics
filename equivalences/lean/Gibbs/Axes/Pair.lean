import Gibbs.Axes.Generate

/-! # Twirl both commuting copies at a linear cost in the support size -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}


variable [Nonempty μ]

theorem pair (t : Together f g) (i : I ⊆ Λ)
    (l : ∀ z : Λ, z.val ∈ I → ∀ j, size H (f (onsite Λ (z,j))) ≤ b)
    (r : ∀ z : Λ, z.val ∈ I → ∀ j, size H (g (onsite Λ (z,j))) ≤ b) :
    ∃ B : Op μ, (∀ X, Supported I X → Commute B (f X) ∧ Commute B (g X)) ∧
      ‖H-B‖ ≤ 6 * I.card * b := by
  let E : Bool → Op (Bits Λ) →⋆ₐ[ℂ] Op μ := fun z => if z then f else g
  let Z : ↥I → Λ := fun z => ⟨z.val,i z.property⟩
  let V := fun a : Bool × ↥I × Axis => E a.1 (onsite Λ (Z a.2.1,a.2.2))
  have s (a b : Bool × ↥I × Axis) :
      Commute (V a) (V b) ∨ V a * V b = -(V b * V a) := by
    rcases a with ⟨_|_,x,j⟩ <;> rcases b with ⟨_|_,y,k⟩
    · exact signed g _ _ _ _
    · exact Or.inl (t _ _).symm
    · exact Or.inl (t _ _)
    exact signed f _ _ _ _
  obtain ⟨B,h,k⟩ := reflect V
    (fun a => CStarRing.norm_of_mem_unitary (tensor_unit _ (onsite_unitary _ _)))
    (fun a => by unfold V;rw [←map_mul,onsite_square,map_one]) s H univ
  refine ⟨B,fun X v => ⟨generate i (fun z w j => h (true,⟨z.val,w⟩,j) (mem_univ _)) v,
    generate i (fun z w j => h (false,⟨z.val,w⟩,j) (mem_univ _)) v⟩,?_⟩
  have w (a : Bool × ↥I × Axis) : size H (V a) ≤ b := by
    rcases a with ⟨_|_,x,j⟩
    · exact r (Z x) x.property j
    exact l (Z x) x.property j
  refine k.trans ((sum_le_sum (fun a _ => w a)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_coe,show Fintype.card Axis = 3 from Fintype.card_fin 3]
  push_cast
  ring

end Gibbs.Axes
