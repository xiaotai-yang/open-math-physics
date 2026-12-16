import Gibbs.Production.Kraus

/-! # The exact CKG generator and every idle extension have positive squares -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate
namespace Gibbs.Production
variable {μ κ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {B S : State μ} {L : Generator μ} {A C U : Op μ} {z w : ℂ}

open CKG
variable {ι : Type} [Fintype ι]

lemma Jumps.extend {G : Op μ} {F : ι → Op μ} (h : Jumps L G F) :
    Jumps (amplify L κ) (G ⊗ₖ (1 : Op κ)) (fun n => F n ⊗ₖ (1 : Op κ)) := by
  intro A
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  suffices e : blockMap a b (amplify L κ A) = blockMap a b
      ((∑ n, (F n ⊗ₖ (1 : Op κ))ᴴ * A * (F n ⊗ₖ (1 : Op κ))) -
       (G ⊗ₖ (1 : Op κ))ᴴ * A - A * (G ⊗ₖ (1 : Op κ))) from
    congrArg (fun M : Op μ => M i j) e
  simp only [amplify_block, h _, map_sub, map_sum, conjTranspose_kronecker,
    conjTranspose_one, block_left, block_right]

lemma amp_unit (u : L 1 = 0) : (amplify L κ) 1 = 0 := by
  rw [←one_kronecker_one,amplify_tensor,u,zero_kronecker]

lemma ckg_square (D : Energy μ) (P : ι → Op μ) : Square (generator D P) := by
  apply Square.sum
  intro i
  obtain ⟨G,F,h⟩ := single_kraus D (P i)
  exact (show Jumps _ G F from h).square (single_unital D _)

lemma ckg_extend (D : Energy μ) (P : ι → Op μ) : Square (amplify (generator D P) κ) := by
  rw [generator,amplify_sum]
  apply Square.sum
  intro i
  obtain ⟨G,F,h⟩ := single_kraus D (P i)
  exact (show Jumps _ G F from h).extend.square (amp_unit (single_unital D _))

lemma ckg_star (D : Energy μ) (P : ι → Op μ) (A : Op μ) :
    (generator D P A)ᴴ = generator D P Aᴴ := by
  rw [generator_apply,conjTranspose_sum,generator_apply]
  exact sum_congr rfl fun i _ => by
    obtain ⟨G,F,h⟩ := single_kraus D (P i)
    exact (show Jumps _ G F from h).star _

end Gibbs.Production
