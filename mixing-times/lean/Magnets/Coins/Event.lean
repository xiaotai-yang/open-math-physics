import Magnets.Coins.Growth
import Magnets.Coins.Replace

/-! # Complement, restriction and the cost of forcing open bonds -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

lemma chance_eq (p : ℝ) (K : Finset α) (A : Finset α → Prop) :
    chance p K A = expect p K fun F => flag (A F) := rfl

lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp

lemma flag_not (P : Prop) : flag (¬P) = 1 - flag P := by
  by_cases h : P <;> simp [flag,h]

lemma chance_not (p : ℝ) (K : Finset α) (A : Finset α → Prop) :
    chance p K (fun F => ¬ A F) = 1 - chance p K A := by
  simp only [chance_eq,flag_not,expect_sub,expect_const]

lemma chance_iff (p : ℝ) (h : ∀ F ⊆ K, A F ↔ B F) : chance p K A = chance p K B :=
  expect_congr p (f:=fun F => flag (A F)) (g:=fun F => flag (B F))
    fun F s => congrArg flag (propext (h F s))

lemma chance_restrict (p : ℝ) (k : L ⊆ K) (A : Finset α → Prop) :
    chance p K (fun F => A (F ∩ L)) = chance p L A :=
  expect_restrict p k (fun F => flag (A F))

lemma chance_diff (p : ℝ) (m : ∀ F ⊆ K, B F → A F) :
    chance p K (fun F => A F ∧ ¬B F) = chance p K A - chance p K B := by
  simp only [chance_eq]
  rw [←expect_sub]
  refine expect_congr _ fun F h => ?_
  by_cases b : B F
  · simp [flag,b,m F h b]
  rw [and_iff_left b,flag_no b,sub_zero]

theorem force_open (h : p ∈ Set.Icc (0:ℝ) 1) (s : L ⊆ K)
    (j : ∀ F ⊆ K, A F → B (F ∪ L)) :
    p^L.card * chance p K A ≤ chance p K B := by
  rw [chance_eq,chance_eq,←expect_scale,resample_fixed p s (fun F => flag (B F))]
  refine expect_le h fun F f => ?_
  have g (G : Finset α) (_ : G ∈ L.powerset) :=
    mul_nonneg (mass_nn h L G) (flag_nn (B (replacePart L F G)))
  by_cases m : A F
  · apply le_trans _ (single_le_sum g (mem_powerset.mpr (Subset.refl L)))
    rw [flag_yes m,replacePart,sdiff_union_self_eq_union,flag_yes (j F f m),mass]
    simp
  rw [flag_no m,mul_zero]
  exact sum_nonneg g

end Magnets
