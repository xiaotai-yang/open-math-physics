import Gibbs.Production.Tensor
import Gibbs.Remote.Tensor

/-! # Eliminating the memory change of coordinates block by block -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

lemma wrap_blocks {T : State κ} (p : B.Faithful) (q : T.Faithful)
    (L : Generator μ) (i j : κ) (A : Op (μ × κ)) :
    ∃ C : Op μ, blockMap i j (wrap (B.prod T) A) = wrap B C ∧
      blockMap i j (wrap (B.prod T) (amplify L κ A)) = wrap B (L C) := by
  induction A using Remote.tensor_induction with
  | zero => exact ⟨0,by simp [wrap],by simp [wrap]⟩
  | add A A' h k =>
    obtain ⟨C,u,v⟩ := h
    obtain ⟨W,f,g⟩ := k
    exact ⟨C+W,by rw [wrap_add,map_add,u,f,wrap_add],
      by rw [map_add,wrap_add,map_add,v,g,map_add,wrap_add]⟩
  | tensor X Y =>
    exact ⟨(wrap T Y i j) • X,by rw [wrap_prod p q,blockMap_tensor,wrap_smul],
      by rw [amplify_tensor,wrap_prod p q,blockMap_tensor,map_smul,wrap_smul]⟩

end Gibbs.Production
