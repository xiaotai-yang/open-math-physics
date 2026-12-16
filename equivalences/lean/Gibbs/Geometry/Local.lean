import Gibbs.Geometry.Split
import Gibbs.Quantum.Embedding

/-!
# Local matrix algebras on arbitrary finite supports
The inclusion is computed by an exact tensor decomposition. Nested inclusions
agree, and disjoint supports give commuting subalgebras.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs
variable {α : Type*} [DecidableEq α] {X Y Λ : Finset α}

def localOp (h : X ⊆ Λ) : Op (Bits X) →⋆ₐ[ℂ] Op (Bits Λ) := onFactor (split h)

lemma localOp_entry (h : X ⊆ Λ) (A : Op (Bits X)) (s t : Bits Λ)
    [Decidable (AgreeOff X s t)] :
    localOp h A s t = if AgreeOff X s t then A (selectBits h s) (selectBits h t) else 0 := by
  rw [localOp, onFactor_apply, submatrix_apply, kroneckerMap_apply, split_fst, split_fst,
    split_snd, split_snd, one_apply]
  simp [rest_eq_iff]

lemma localOp_id (A : Op (Bits Λ)) : localOp (Subset.refl Λ) A = A := by
  classical
  ext s t : 1
  have h : AgreeOff Λ s t := fun i hi => (hi i.property).elim
  rw [localOp_entry, if_pos h]
  rfl

lemma localOp_trans (h : X ⊆ Y) (k : Y ⊆ Λ) (A : Op (Bits X)) :
    localOp k (localOp h A) = localOp (h.trans k) A := by
  classical
  ext s t : 1
  rw [localOp_entry, localOp_entry, localOp_entry, agreeOff_trans h k s t,
    select_trans, select_trans]
  split_ifs <;> simp_all

lemma localOp_complement (h : X ⊆ Λ) (A : Op (Bits (Λ \ X))) :
    localOp (sdiff_subset : Λ \ X ⊆ Λ) A =
      ((1 : Op (Bits X)) ⊗ₖ A).submatrix (split h) (split h) := by
  classical
  ext s t : 1
  have k : AgreeOff (Λ \ X) s t ↔ selectBits h s = selectBits h t := by
    constructor
    · intro a
      funext i
      exact a ⟨i.val,h i.property⟩ (by simp [i.property])
    · intro a i hi
      have hi' : i.val ∈ X := by simpa [i.property] using hi
      exact congrFun a ⟨i.val,hi'⟩
  rw [localOp_entry, submatrix_apply, kroneckerMap_apply, split_fst, split_fst,
    split_snd, split_snd, one_apply]
  simp [k]

theorem localOp_disjoint (h : X ⊆ Λ) (k : Y ⊆ Λ) (d : Disjoint X Y)
    (A : Op (Bits X)) (B : Op (Bits Y)) : Commute (localOp h A) (localOp k B) := by
  have u : Y ⊆ Λ \ X := fun i hi =>
    mem_sdiff.mpr ⟨k hi,fun hx => Finset.disjoint_left.mp d hx hi⟩
  let C := localOp u B
  have a : localOp k B = ((1 : Op (Bits X)) ⊗ₖ C).submatrix (split h) (split h) :=
    (localOp_trans u sdiff_subset B).symm.trans (localOp_complement h C)
  rw [a]
  change localOp h A * _ = _ * localOp h A
  rw [localOp, onFactor_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one, one_mul, one_mul]

lemma localOp_norm (h : X ⊆ Λ) (A : Op (Bits X)) : ‖localOp h A‖ ≤ ‖A‖ :=
  embed_norm _ _

theorem State.local_marginal (ρ : State (Bits Λ)) (h : X ⊆ Λ) :
    ∃ σ : State (Bits X), ∀ A, σ.mean A = ρ.mean (localOp h A) :=
  ρ.factor (split h)

end Gibbs
