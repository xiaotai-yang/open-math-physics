import Gibbs.Dilute.Rooted

/-! # Budget with two exponential reserves for nonvanishing and positivity -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

structure Reserve (G : Graph α) (S : Finset α) (z p m : α → ℝ) : Prop where
  nonneg : ∀ x ∈ S, 0 ≤ z x
  active : ∀ x ∈ S, 0 ≤ p x
  small : ∀ x ∈ S, p x ≤ 1
  node : ∀ x ∈ S, z x * Real.exp (2*m x) ≤ p x / 2
  budget : Budget G S p m

variable {p m z : α → ℝ}
omit [DecidableEq α] in
lemma Reserve.shrink (h : Reserve G S z p m) (v : T ⊆ S) : Reserve G T z p m :=
  ⟨fun _ i => h.nonneg _ (v i),fun _ i => h.active _ (v i),
    fun _ i => h.small _ (v i),fun _ i => h.node _ (v i),h.budget.shrink h.active v⟩

def bill (p : α → ℝ) (S T : Finset α) := ∏ y ∈ S \ T, (1 + p y)

lemma Reserve.bill_le (h : Reserve G S z p m) (c : C ⊆ S) (x : α) :
    bill p (S.erase x) (far G S C) ≤ Real.exp (∑ i ∈ C, m i) := by
  have b (y : α) (i : y ∈ S) := le_add_of_nonneg_right (a := (1:ℝ)) (h.active _ i)
  apply le_trans (b := bill p S (far G S C))
  · apply prod_le_prod_of_subset_of_one_le
    · rw [erase_sdiff_comm]; exact erase_subset _ _
    · exact fun _ i => zero_le_one.trans (b _ (mem_erase.mp (mem_sdiff.mp i).1).2)
    · exact fun _ i _ => b _ (mem_sdiff.mp i).1
  apply le_trans _ (Real.exp_le_exp.mpr (h.budget.removed h.active c))
  rw [Real.exp_sum]
  exact prod_le_prod (fun _ i => zero_le_one.trans (b _ (mem_sdiff.mp i).1))
    (fun y _ => (add_comm _ _).le.trans (Real.add_one_le_exp (p y)))

lemma Reserve.payment (h : Reserve G S z p m) (i : x ∈ S) :
    ∑ C ∈ roots G S x, (∏ y ∈ C, z y) * bill p (S.erase x) (far G S C) ≤ p x / 2 := by
  have b : Budget G S (fun y => p y/2) m :=
    fun y j => (sum_le_sum (s := touch G S y)
      (fun t v => half_le_self (h.active _ (mem_touch.mp v).1))).trans (h.budget _ j)
  have k (y : α) (j : y ∈ S) : z y * Real.exp (m y) * Real.exp (m y) ≤ p y/2 := by
    rw [mul_assoc,← Real.exp_add,← two_mul]
    exact h.node y j
  apply le_trans _ (b.rooted (z := fun y => z y * Real.exp (m y))
    (fun _ j => mul_nonneg (h.nonneg _ j) (Real.exp_pos _).le) k i)
  refine sum_le_sum fun C j => ?_
  have v := (mem_roots.mp j).1
  rw [prod_mul_distrib,← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (h.bill_le v _) (prod_nonneg fun _ l => h.nonneg _ (v l))


end Gibbs.Dilute
