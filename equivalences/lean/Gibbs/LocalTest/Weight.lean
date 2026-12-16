import Gibbs.LocalTest.Vacuum
import Gibbs.Insertion.Least

/-! # A support charge for unnormalized linear tests -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.LocalTest
open Recovery Remote CkgGap Double Alignment Purity CompactChange Register Register.Vacuum
open Rotation Refinement
variable {d R n m s k : ℕ} {Λ X Y S T I W : Region d} {z : Site d}
  {a b c u v x y t r J K L δ ε : ℝ}
  {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
  {D G : Layout d} {w : Vacuum D} {A B P Q U V : Op μ}
  {f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ} {g : Op ι →⋆ₐ[ℂ] Op μ}
  {i : I ⊆ Λ} {j : S ⊆ Λ} {l : T ⊆ Λ}
variable {F : Op μ →L[ℂ] ℂ} {C : ℝ}

def cost (δ : ℝ) (I : Region d) := exp (δ*I.card)

lemma cost_pos (δ : ℝ) (I : Region d) : 0 < cost δ I := exp_pos _

lemma cost_one (h : 0 ≤ δ) (I : Region d) : 1 ≤ cost δ I :=
  one_le_exp (by positivity)

lemma cost_union (h : 0 ≤ δ) (w : δ*S.card ≤ 1/2) (I : Region d) :
    cost δ (I ∪ S) ≤ 2 * cost δ I := by
  have e : ((I ∪ S).card : ℝ) ≤ I.card + (S.card:ℝ) := by
    exact_mod_cast card_union_le I S
  refine (exp_le_exp.mpr (show δ*((I ∪ S).card:ℝ) ≤ 1/2+δ*I.card by
    apply (mul_le_mul_of_nonneg_left e h).trans
    rw [mul_add,add_comm]
    exact add_le_add w le_rfl)).trans ?_
  rw [exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have a := add_one_le_exp (-(1/2:ℝ))
  rw [exp_neg] at a
  have k : 1/2 ≤ (exp (1/2))⁻¹ := by linarith
  rw [le_inv_comm₀ (by norm_num) (exp_pos _)] at k
  norm_num at k
  exact k

lemma cost_drop (p : z ∈ I) (δ : ℝ) :
    cost δ (I.erase z) = exp (-δ) * cost δ I := by
  rw [cost,cost,←exp_add,card_erase_of_mem p,Nat.cast_sub (card_pos.mpr ⟨z,p⟩),
    Nat.cast_one]
  congr 1
  ring

def Estimate (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (F : Op μ →L[ℂ] ℂ) (δ K : ℝ) :=
  0 ≤ K ∧ ∀ (I : Region d) (i : I ⊆ Λ) (A : Op μ), Placed D f i A →
    ‖F A‖ ≤ K * cost δ I * ‖A‖

lemma first (f : Op (D.V Λ) →⋆ₐ[ℂ] Op μ) (F : Op μ →L[ℂ] ℂ) (h : 0 ≤ δ) :
    Estimate f F δ ‖F‖ :=
  ⟨norm_nonneg F,fun I _ A _ => (F.le_opNorm A).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (norm_nonneg F) (cost_one h I)) (norm_nonneg _))⟩

end Gibbs.LocalTest
