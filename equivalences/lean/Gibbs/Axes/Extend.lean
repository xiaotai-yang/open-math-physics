import Gibbs.Axes.Witness

/-! # Extending local commutator estimates to spectators -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Axes
open Recovery Double Remote Register
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {A B H P Q U V : Op μ} {a b c δ ε K : ℝ}
  {d p q m n r s : ℕ} {Λ I J : Region d} {x y : Site d}
  {f g : Op (Bits Λ) →⋆ₐ[ℂ] Op μ}

open Patch Direct Weight Sandwich
variable {D G : Layout d} {i : I ⊆ Λ} {u : Op (D.V Λ) →⋆ₐ[ℂ] Op μ}
  {X Y : Op (D.V Λ)}

lemma Close.extend (h : Close u i H b) (G : Layout d) :
    Close (D := D.pair G) (tensorOp u (StarAlgHom.id ℂ (Op (G.V Λ)))) i
      (leftOp μ _ H) b := by
  obtain ⟨B,k,l⟩ := h
  refine ⟨leftOp _ _ B,?_,?_⟩
  · rintro _ ⟨Z,rfl⟩
    change Op (D.V I × G.V I) at Z
    change Commute (leftOp μ (G.V Λ) B) ((tensorOp u (StarAlgHom.id ℂ (Op (G.V Λ))))
      (tensorOp (D.incl i) (G.incl i) Z))
    induction Z using tensor_induction with
    | zero => rw [map_zero,map_zero];exact Commute.zero_right _
    | add X Y a c => rw [map_add,map_add];exact a.add_right c
    | tensor X Y =>
      rw [tensor_test,tensor_test,← Register.left_right]
      exact ((k _ (Local.at D i X)).map _).mul_right (lr _ _ _ _)
  rw [←map_sub]
  exact (embed_norm _ _).trans l

lemma rough (A H : Op μ) : size H A ≤ 2*‖H‖*‖A‖ := by
  apply (norm_sub_le (H*A) (A*H)).trans
  apply (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
  ring

lemma Close.estimate (h : Close u i H b) (k : Local D i X) : size H (u X) ≤ 2*b*‖X‖ := by
  obtain ⟨B,s,l⟩ := h
  have e : size H (u X) = size (H-B) (u X) := by
    rw [size,size,Matrix.sub_mul,Matrix.mul_sub,(s _ k).eq,sub_sub_sub_cancel_right]
  rw [e]
  exact (rough _ _).trans (mul_le_mul (by gcongr) (embed_norm _ _) (norm_nonneg _)
    (mul_nonneg zero_le_two ((norm_nonneg _).trans l)))

end Gibbs.Axes
