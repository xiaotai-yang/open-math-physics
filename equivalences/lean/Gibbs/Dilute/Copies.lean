import Gibbs.Dilute.Union
import Gibbs.Dilute.Nonzero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dominating joint occupation in two independent copies -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

variable {z w : α → ℝ} {u : Finset α → ℝ}

def Positive (S : Finset α) (f : Finset α → ℝ) :=
  ∀ T ⊆ S, 0 ≤ f T
def Dom (S : Finset α) (f : Finset α → ℂ) (u : Finset α → ℝ) :=
  ∀ T ⊆ S, ‖f T‖ ≤ u T

lemma pair_sub {P : Finset α × Finset α} (i : P ∈ pairs T) (t : T ⊆ S) :
    P.1 ⊆ S ∧ P.2 ⊆ S := by
  have k : P.1 ∪ P.2 ⊆ S := (mem_pairs.mp i).le.trans t
  exact ⟨subset_union_left.trans k,subset_union_right.trans k⟩

lemma Positive.fuse (a : Positive S u) : Positive S (Dilute.fuse u u) := by
  intro T t
  apply sum_nonneg
  intro P i
  have k := pair_sub i t
  exact mul_nonneg (a _ k.1) (a _ k.2)

lemma Dom.fuse {f g : Finset α → ℂ} (a : Dom S f u) (b : Dom S g u) :
    Dom S (Dilute.fuse f g) (Dilute.fuse u u) := by
  intro T t
  refine (norm_sum_le _ _).trans (sum_le_sum fun P i => ?_)
  have k := pair_sub i t
  rw [norm_mul]
  exact mul_le_mul (a _ k.1) (b _ k.2) (norm_nonneg _) ((norm_nonneg _).trans (a _ k.1))

lemma doubled (S : Finset α) (z : α → ℝ) :
    fuse (fun C => ∏ x ∈ C, z x) (fun C => ∏ x ∈ C, z x) S =
      ∏ x ∈ S, (2*z x + z x*z x) := by
  apply Z_injective (v := fun C => ∏ x ∈ C, (2*z x + z x*z x))
  intro T _
  rw [Z_fuse]
  simp only [Z,← prod_one_add,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => by ring

lemma Positive.doubled_major (a : Positive S u) (b : Major S u z)
    (h : ∀ x ∈ S, z x ≤ 1) : Major S (Dilute.fuse u u) (fun x => 3 * z x) := by
  intro T t
  have e (A : Finset α) (i : A ⊆ S) : u A ≤ ∏ x ∈ A, z x :=
    (le_abs_self _).trans (b _ i)
  have g (x : α) (i : x ∈ S) : 0 ≤ z x := by
    have l := singleton_subset_iff.mpr i
    simpa using (a _ l).trans (e _ l)
  rw [Real.norm_of_nonneg (a.fuse _ t)]
  apply le_trans (b := Dilute.fuse (fun C => ∏ x ∈ C, z x) (fun C => ∏ x ∈ C, z x) T)
  · refine sum_le_sum fun P i => ?_
    have k := pair_sub i t
    exact mul_le_mul (e _ k.1) (e _ k.2) (a _ k.2) ((a _ k.1).trans (e _ k.1))
  rw [doubled]
  refine prod_le_prod ?_ ?_
  · intro x i
    have l := g x (t i)
    positivity
  · intro x i
    nlinarith [mul_le_mul_of_nonneg_left (h _ (t i)) (g _ (t i))]


end Gibbs.Dilute
