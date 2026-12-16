import Gibbs.Dilute.Factor
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Finite differences indexed by subsets -/
noncomputable section
open Finset Gibbs.Dilute
namespace Gibbs.Mask
variable {α : Type} [DecidableEq α] {x : α} {S T U A B C : Finset α}
  {E : Type*} [AddCommGroup E] [Module ℝ E]

def part (f : Finset α → E) (A : Finset α) :=
  ∑ C ∈ A.powerset, ((-1 : ℝ)^C.card) • f (A \ C)

@[simp] lemma empty_part (f : Finset α → E) : part f ∅ = f ∅ := by simp [part]

lemma step (f : Finset α → E) (h : x ∉ S) :
    part f (insert x S) = part (fun T => f (insert x T)) S - part f S := by
  rw [part,sum_powerset_insert h,sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun T t => by
      rw [insert_sdiff_of_notMem _ (fun i => h (mem_powerset.mp t i))]
  · rw [part,← sum_neg_distrib]
    refine sum_congr rfl fun T t => ?_
    rw [insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem (fun i => h (mem_sdiff.mp i).1),
      card_insert_of_notMem (fun i => h (mem_powerset.mp t i)),pow_succ,mul_neg_one,neg_smul]

@[simp] theorem reconstruct (f : Finset α → E) (S : Finset α) : Z (part f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | insert x S h ih =>
    rw [Z,sum_powerset_insert h]
    rw [sum_congr (s₁ := S.powerset) (f := fun U => part f (insert x U)) rfl
      (fun U i => step f (fun a => h (mem_powerset.mp i a))),sum_sub_distrib,add_sub_cancel]
    exact ih (fun T => f (insert x T))

lemma part_eq {f g : Finset α → E} (h : ∀ T ⊆ S, Z g T = f T) : part f S = g S :=
  Z_injective (fun T i => (reconstruct f T).trans (h T i).symm)

lemma constant (a : E) (s : S.Nonempty) : part (fun _ => a) S = 0 := by
  obtain ⟨x,i⟩ := s
  rw [← insert_erase i,step _ (notMem_erase _ _),sub_self]

lemma linear {ι : Type*} (P : Finset ι) (f : ι → Finset α → E) (S : Finset α) :
    part (fun A => ∑ i ∈ P, f i A) S = ∑ i ∈ P, part (f i) S := by
  simp only [part,smul_sum]
  rw [sum_comm]


end Gibbs.Mask
