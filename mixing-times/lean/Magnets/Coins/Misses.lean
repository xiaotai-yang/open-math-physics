import Magnets.Coins.Product

/-! # Failure to retain any of several prescribed sets -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {l : ι → Finset α}

theorem misses {a : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1)
    (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j))
    (w : ∀ i ∈ s, a ≤ p^(l i).card)
    (r : ∀ F ⊆ K, A F → ∀ i ∈ s, ¬l i ⊆ F) :
    chance p K A ≤ exp (-(s.card:ℝ)*a) := by
  let f (i : ι) (F : Finset α) : ℝ := 1 - (if F = l i then 1 else 0)
  have b (i) (F) : 0 ≤ f i F := by unfold f;split <;> simp
  have y (i) (t : i ∈ s) : expect p (l i) (f i) ≤ 1-a := by
    unfold f
    rw [expect_sub,expect_const,all_drawn]
    exact sub_le_sub_left (w i t) _
  refine le_trans (expect_le h ?_) (independent_misses h k v (fun i _ F _ => b i F) y)
  intro F u
  split
  · rename_i e
    apply ge_of_eq
    exact prod_eq_one fun i m => by
      have z : F ∩ l i ≠ l i := fun s => r F u e i m (s.symm.subset.trans inter_subset_left)
      simp [f,z]
  exact prod_nonneg (fun i _ => b i _)

end Magnets
