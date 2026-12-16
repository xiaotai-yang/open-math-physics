import Gibbs.Dilute.Reserve
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith

/-! # One ordered inequality for scalar and operator partition sums -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}
variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E]
  {p m z : α → ℝ} {L : Finset α → E}

def Scales (E : Type*) [AddCommGroup E] [PartialOrder E] [Module ℝ E] :=
  ∀ {r : ℝ} {a : E}, 0 ≤ r → 0 ≤ a → 0 ≤ r • a

lemma Scales.right (q : Scales E) {r : ℝ} {a b : E} (p : 0 ≤ r) (k : a ≤ b) :
    r • a ≤ r • b := by
  rw [← sub_nonneg,← smul_sub]
  exact q p (sub_nonneg.mpr k)

lemma Scales.left (q : Scales E) {r s : ℝ} {a : E} (p : r ≤ s) (k : 0 ≤ a) :
    r • a ≤ s • a := by
  rw [← sub_nonneg,← sub_smul]
  exact q (sub_nonneg.mpr p) k

def Paid (p : α → ℝ) (L : Finset α → E) (S : Finset α) :=
  0 ≤ L S ∧ ∀ T ⊆ S, L T ≤ bill p S T • L S

lemma next_rate (q : Scales E) {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1)
    {v w : E} (j : 0 ≤ v) (k : v ≤ w + (r/2) • v) : 0 ≤ w ∧ v ≤ (1+r) • w := by
  have e : (1 - r/2) • v ≤ w := by rw [sub_smul,one_smul]; exact sub_le_iff_le_add.mpr k
  refine ⟨(q (by linarith : 0 ≤ 1-r/2) j).trans e,?_⟩
  apply le_trans _ (q.right (add_nonneg zero_le_one a) e)
  rw [smul_smul]
  conv_lhs => rw [← one_smul ℝ v]
  exact q.left (by nlinarith) j

lemma Reserve.rate (h : Reserve G S z p m) (q : Scales E) (x : α) (i : x ∈ S)
    (r : Paid p L (S.erase x))
    (k : L (S.erase x) ≤ L S + ∑ C ∈ roots G S x, (∏ y ∈ C, z y) • L (far G S C)) :
    0 ≤ L S ∧ L (S.erase x) ≤ (1 + p x) • L S := by
  apply next_rate q (h.active x i) (h.small x i) r.1
  apply le_trans k
  apply add_le_add le_rfl
  apply le_trans _ (q.left (h.payment i) r.1)
  rw [sum_smul]
  apply sum_le_sum
  intro C g
  obtain ⟨s,_,j⟩ := mem_roots.mp g
  rw [mul_smul]
  exact q.right (prod_nonneg fun _ v => h.nonneg _ (s v)) (r.2 _ (far_erase j))

lemma Reserve.paid (h : Reserve G S z p m) (q : Scales E) (n : 0 ≤ L ∅)
    (ih : ∀ U ⊂ S, Paid p L U)
    (r : ∀ x ∈ S, 0 ≤ L S ∧ L (S.erase x) ≤ (1 + p x) • L S) : Paid p L S := by
  refine ⟨?_,?_⟩
  · rcases S.eq_empty_or_nonempty with e|⟨x,i⟩
    · rwa [e]
    · exact (r x i).1
  intro T t
  by_cases j : T = S
  · subst T; simp [bill]
  obtain ⟨x,i,u⟩ := ssubset_iff_exists_subset_erase.mp
    (show T ⊂ S from ⟨t,fun k => j (Subset.antisymm t k)⟩)
  apply le_trans ((ih _ (erase_ssubset i)).2 T u)
  apply le_trans (q.right (prod_nonneg (fun _ l => add_nonneg zero_le_one
    (h.active _ (mem_erase.mp (mem_sdiff.mp l).1).2))) (r x i).2)
  rw [smul_smul,bill,erase_sdiff_comm,prod_erase_mul _ _
    (mem_sdiff.mpr ⟨i,fun e => (mem_erase.mp (u e)).1 rfl⟩)]


end Gibbs.Dilute
