import Gibbs.Contraction.Estimator

/-! # Removing a register on which all observables commute -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open Recovery
namespace Contraction
variable {μ κ ι : Type*} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq μ] in
lemma through_block {W : Op (μ × ι)} {B : Op μ}
    (h : Commute W (B ⊗ₖ (1 : Op ι))) (a b : ι) : Commute (blockMap a b W) B := by
  rw [Commute,SemiconjBy,← block_right,← block_left,h.eq]

lemma drop_register {W : Op (μ × ι)}
    (h : ∀ B : Op ι, Commute W ((1 : Op μ) ⊗ₖ B)) :
    ∃ C, W = C ⊗ₖ (1 : Op ι) := by
  let g := renameOp (Equiv.prodComm ι μ)
  have q (i l : μ) : ∃ z : ℂ, blockMap i l (g W) = z • (1 : Op ι) := by
    have k (B : Op ι) : Commute (g W) (B ⊗ₖ (1 : Op μ)) := by
      have e : g ((1 : Op μ) ⊗ₖ B) = B ⊗ₖ (1 : Op μ) := by
        ext ⟨a,x⟩ ⟨b,y⟩ : 1
        change (1 : Op μ) x y * B a b = B a b * (1 : Op μ) x y
        exact mul_comm _ _
      rw [← e]
      exact (h B).map g
    obtain ⟨z,m⟩ := Matrix.mem_range_scalar_of_commute_single (M := blockMap i l (g W))
      (fun a b _ => (through_block (k _) i l).symm)
    refine ⟨z,?_⟩
    rw [← m]
    ext a b : 1
    by_cases d : a = b <;> simp [scalar_apply,d]
  choose z q using q
  refine ⟨Matrix.of z,?_⟩
  ext ⟨i,a⟩ ⟨l,b⟩ : 1
  rw [kronecker_apply]
  exact congrArg (fun X : Op ι => X a b) (q i l)

omit [DecidableEq μ] in
lemma tensor_commutes [Nonempty ι] {X Y : Op μ}
    (h : Commute (X ⊗ₖ (1 : Op ι)) (Y ⊗ₖ (1 : Op ι))) : Commute X Y := by
  let i : ι := Classical.arbitrary ι
  have k := through_block h i i
  rwa [blockMap_tensor,one_apply_eq,one_smul] at k

end Contraction
end Gibbs
