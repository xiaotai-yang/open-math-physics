import Gibbs.CKG.Generator
import Gibbs.Quantum.Amplify
import Gibbs.Quantum.Loss

/-!
# Positivity with any idle memory
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker
namespace Gibbs
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma block_left (a b : κ) (A : Op (ι × κ)) (C : Op ι) :
    blockMap a b ((C ⊗ₖ (1 : Op κ)) * A) = C * blockMap a b A := by
  ext i j : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply]

omit [DecidableEq ι] in
lemma block_right (a b : κ) (A : Op (ι × κ)) (C : Op ι) :
    blockMap a b (A * (C ⊗ₖ (1 : Op κ))) = blockMap a b A * C := by
  ext i j : 1
  simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply]

variable [Fintype μ]

lemma amplify_kraus {L : Generator ι} {B : Op ι} (F : μ → Op ι)
    (h : ∀ A, L A = (∑ n, (F n)ᴴ * A * F n) - Bᴴ * A - A * B) :
    HasLoss (amplify L κ) (B ⊗ₖ (1 : Op κ)) := by
  apply HasLoss.of_kraus (fun n => F n ⊗ₖ (1 : Op κ))
  intro A
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  suffices e : blockMap a b (amplify L κ A) = blockMap a b
      ((∑ n, (F n ⊗ₖ (1 : Op κ))ᴴ * A * (F n ⊗ₖ (1 : Op κ))) -
       (B ⊗ₖ (1 : Op κ))ᴴ * A - A * (B ⊗ₖ (1 : Op κ))) from
    congrArg (fun M : Op ι => M i j) e
  simp only [amplify_block, h, map_sub, map_sum, conjTranspose_kronecker,
    conjTranspose_one, block_left, block_right]

lemma amplify_sum (L : μ → Generator ι) :
    amplify (∑ k, L k) κ = ∑ k, amplify (L k) κ := by
  apply ContinuousLinearMap.ext
  intro A
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  suffices e : blockMap a b (amplify (∑ k, L k) κ A) =
      blockMap a b ((∑ k, amplify (L k) κ) A) from congrArg (fun M : Op ι => M i j) e
  simp only [amplify_block, ContinuousLinearMap.sum_apply, map_sum]

namespace CKG
variable (D : Energy ι) (P : μ → Op ι)

theorem generator_loss : ∃ B, HasLoss (generator D P) B := by
  choose B F h using fun k => single_kraus D (P k)
  exact ⟨∑ k, B k, HasLoss.sum fun k => HasLoss.of_kraus (F k) (h k)⟩

theorem positive {t : ℝ} (ht : 0 ≤ t) : Positive (flow (generator D P) t) := by
  obtain ⟨_, h⟩ := generator_loss D P
  exact h.flow ht

/-- The full matrix of blocks stays positive, including its off-diagonal blocks
in the quadratic form. -/
theorem completely_positive {t : ℝ} (ht : 0 ≤ t) :
    Positive (amplify (flow (generator D P) t) κ) := by
  choose B F h using fun k => single_kraus D (P k)
  rw [← flow_amplify, generator, amplify_sum]
  exact (HasLoss.sum (B := fun k => B k ⊗ₖ (1 : Op κ))
    (fun k => amplify_kraus (F k) (h k))).flow ht

end CKG
end Gibbs
