import Gibbs.Peierls.Minimal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting a rooted cut by independent binary marks

Fix the marks on the neighborhood of C to be precisely C and leave
every other mark free. A cut of size k fixes at most 18k marks.
-/
namespace Gibbs.Peierls
open Finset
variable {n k : ℕ} {i : Index n} {C M : Finset (Bond n)}

def free (C : Finset (Bond n)) := univ \ neighborhood C

def choices (C : Finset (Bond n)) :=
  (free C).powerset.image fun F => C ∪ F

lemma marks {M : Finset (Bond n)} (p : M ∈ choices C) : Marked C M := by
  obtain ⟨F,u,rfl⟩ := mem_image.mp p
  refine ⟨subset_union_left,?_⟩
  intro e he
  obtain ⟨v,w⟩ := mem_inter.mp he
  exact (mem_union.mp v).resolve_right fun a =>
    (mem_sdiff.mp ((mem_powerset.mp u) a)).2 w

lemma remove_fixed {F : Finset (Bond n)} (p : F ∈ (free C).powerset) :
    (C ∪ F) \ C = F := by
  ext e
  constructor
  · intro h
    have a := mem_sdiff.mp h
    exact (mem_union.mp a.1).resolve_left a.2
  · intro h
    refine mem_sdiff.mpr ⟨mem_union_right _ h,?_⟩
    exact fun u => (mem_sdiff.mp (mem_powerset.mp p h)).2 (sub_neighborhood C u)

lemma choices_count (C : Finset (Bond n)) : (choices C).card = 2 ^ (free C).card := by
  unfold choices
  rw [← card_powerset]
  apply card_image_of_injOn
  intro A hA B hB x
  exact (remove_fixed hA).symm.trans
    ((congrArg (fun F => F \ C) x).trans (remove_fixed hB))

lemma choices_lower (C : Finset (Bond n)) :
    2^Fintype.card (Bond n) ≤ (choices C).card * 2^(18*C.card) := by
  rw [choices_count,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have q : (free C).card + (neighborhood C).card = Fintype.card (Bond n) :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  exact q.ge.trans (Nat.add_le_add_left (neighborhood_size C) _)

theorem rooted_count (e : Bond n) (A : Finset (Finset (Bond n)))
    (p : ∀ C ∈ A, Critical i C) (s : ∀ C ∈ A, C.card = k) (r : ∀ C ∈ A, e ∈ C) :
    A.card ≤ 2^(18*k) := by
  have d : (A : Set (Finset (Bond n))).PairwiseDisjoint choices := by
    intro C hC D hD h
    apply Finset.disjoint_left.mpr
    intro M u v
    exact h ((p C hC).unique (p D hD) (marks u) (marks v)
      ⟨e,mem_inter.mpr ⟨r C hC,r D hD⟩⟩)
  let N := Fintype.card (Bond n)
  have b : ∑ C ∈ A, (choices C).card ≤ 2^N := by
    rw [← card_biUnion d]
    exact (card_le_univ _).trans (Fintype.card_finset.le)
  apply Nat.le_of_mul_le_mul_right (c := 2^N) _ (by exact Nat.pow_pos (by decide))
  calc
    _ = ∑ _C ∈ A, 2^N := (sum_const_nat (by intros;rfl)).symm
    _ ≤ ∑ C ∈ A, (choices C).card * 2^(18*k) := by
      apply sum_le_sum
      intro C hC
      rw [← s C hC]
      exact choices_lower C
    _ ≤ _ := by rw [← sum_mul,mul_comm (2^(18*k))];exact Nat.mul_le_mul_right _ b

end Gibbs.Peierls
