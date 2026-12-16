import Gibbs.Replica.Flag
import Gibbs.Contraction.Inclusion
import Gibbs.Remote.Tensor

/-! # Adding a flag to a kept algebra and to a buffered algebra -/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs.Replica
open Recovery

variable {ι κ μ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype α] [DecidableEq α]
  {j : Op ι →⋆ₐ[ℂ] Op κ} {f : Op κ →⋆ₐ[ℂ] Op μ} {e : Op α →⋆ₐ[ℂ] Op μ}
  {D E : Energy μ} {X Y : Op μ} {δ ε : ℝ}

lemma block_diag (X Y : Op μ) (u v : Bool) :
    blockMap u v (diag X Y) = if u = v then (if u then Y else X) else 0 := by
  ext i l : 1
  rw [blockMap_apply]
  change Contraction.Flag.both X Y (split μ (i,u)) (split μ (l,v)) = _
  cases u <;> cases v <;> rfl

lemma diag_map (f : Op κ →⋆ₐ[ℂ] Op μ) (A B : Op κ) :
    levels Bool f (diag A B) = diag (f A) (f B) := by
  apply block_ext
  intro u v
  rw [block_levels,block_diag,block_diag]
  split_ifs <;> first | rfl | exact map_zero _

lemma left_map (f : Op κ →⋆ₐ[ℂ] Op μ) (A : Op κ) :
    levels Bool f (leftOp κ Bool A) = leftOp μ Bool (f A) :=
  levels_tensor f A 1

lemma sign_map (f : Op κ →⋆ₐ[ℂ] Op μ) : levels Bool f (sign κ) = sign μ := by
  rw [sign,diag_map,map_neg,map_one]

lemma level_commute (b : ∀ A, Commute X (f A)) (B : Op (κ × Bool)) :
    Commute (leftOp μ Bool X) (levels Bool f B) := by
  rw [Commute,SemiconjBy]
  apply block_ext
  intro i l
  change blockMap i l ((X ⊗ₖ (1 : Op Bool)) * levels Bool f B) =
    blockMap i l (levels Bool f B * (X ⊗ₖ (1 : Op Bool)))
  rw [block_left,block_right,block_levels,(b _).eq]

lemma level_comp (f : Op κ →⋆ₐ[ℂ] Op μ) (j : Op ι →⋆ₐ[ℂ] Op κ) :
    (levels Bool f).comp (levels Bool j) = levels Bool (f.comp j) := by
  ext A : 1
  apply block_ext
  intro u v
  rfl

end Gibbs.Replica
