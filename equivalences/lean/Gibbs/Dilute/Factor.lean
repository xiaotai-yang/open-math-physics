import Gibbs.Dilute.Deletion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Factoring finite subset sums -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

lemma cut_join (h : S ⊆ A ∪ B) : S ∩ A ∪ S ∩ B = S :=
  (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr h)

lemma join_left (h : Disjoint A B) (u : S ⊆ A) (v : T ⊆ B) : (S ∪ T) ∩ A = S := by
  rw [union_inter_distrib_right,inter_eq_left.mpr u,
    disjoint_iff_inter_eq_empty.mp (h.symm.mono_left v),union_empty]

lemma join_right (h : Disjoint A B) (u : S ⊆ A) (v : T ⊆ B) : (S ∪ T) ∩ B = T :=
  (congrArg (· ∩ B) (union_comm S T)).trans (join_left h.symm v u)

lemma Z_union {β : Type*} [AddCommMonoid β] (w : Finset α → β) (h : Disjoint A B) :
    Z w (A ∪ B) = ∑ S ∈ A.powerset, ∑ T ∈ B.powerset, w (S ∪ T) := by
  rw [Z,← sum_product' (f := fun S T => w (S ∪ T))]
  refine sum_bij' (fun U _ => (U ∩ A,U ∩ B)) (fun p _ => p.1 ∪ p.2)
    (fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩) ?_ (fun _ u => cut_join (mem_powerset.mp u)) ?_ ?_
  · intro p i
    obtain ⟨a,b⟩ := mem_product.mp i
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp a) (mem_powerset.mp b))
  · rintro ⟨S,T⟩ i
    obtain ⟨a,b⟩ := mem_product.mp i
    exact Prod.ext (join_left h (mem_powerset.mp a) (mem_powerset.mp b))
      (join_right h (mem_powerset.mp a) (mem_powerset.mp b))
  · intro U u
    exact congrArg w (cut_join (mem_powerset.mp u)).symm

lemma Z_injective {β : Type*} [AddCancelCommMonoid β] {u v : Finset α → β}
    (h : ∀ T ⊆ S, Z u T = Z v T) : u S = v S := by
  induction S using strongInductionOn with
  | _ S ih =>
    have a : S ∈ S.powerset := mem_powerset.mpr (Subset.refl _)
    have eq := h S (Subset.refl _)
    rw [Z,Z,← add_sum_erase _ u a,← add_sum_erase _ v a] at eq
    have e : ∑ T ∈ S.powerset.erase S, u T = ∑ T ∈ S.powerset.erase S, v T := by
      apply sum_congr rfl
      intro T i
      obtain ⟨z,b⟩ := mem_erase.mp i
      have t := mem_powerset.mp b
      exact ih T ⟨t,fun g => z (Subset.antisymm t g)⟩ (fun U l => h U (l.trans t))
    rw [e] at eq
    exact add_right_cancel eq

variable {β : Type*} [Semiring β] {w u v : Finset α → β}

def Factors (G : Graph α) (S : Finset α) (w : Finset α → β) :=
  ∀ A ⊆ S, ∀ B ⊆ S, Remote G A B → w (A ∪ B) = w A * w B

lemma Factors.shrink (f : Factors G S w) (t : T ⊆ S) : Factors G T w :=
  fun A i B j => f A (i.trans t) B (j.trans t)

lemma Z_mul (d : Disjoint A B) (h : ∀ U ⊆ A, ∀ V ⊆ B, w (U ∪ V) = u U * v V) :
    Z w (A ∪ B) = Z u A * Z v B := by
  rw [Z_union w d,Z,Z,sum_mul]
  refine sum_congr rfl fun T ht => ?_
  rw [mul_sum]
  exact sum_congr rfl fun H hh => h _ (mem_powerset.mp ht) _ (mem_powerset.mp hh)

lemma Factors.sum (f : Factors G S w) : Factors G S (Z w) :=
  fun _ i _ j d => Z_mul d.disjoint fun _ a _ b => f _ (a.trans i) _ (b.trans j) (d.shrink a b)

theorem Factors.peel (f : Factors G S w) (x : α) :
    Z w S = Z w (S.erase x) + ∑ C ∈ roots G S x, w C * Z w (far G S C) := by
  rw [Dilute.peel w G x]
  congr 1
  refine sum_congr rfl fun C i => ?_
  rw [Z,mul_sum]
  exact sum_congr rfl fun V v => f _ (mem_roots.mp i).1 _ ((mem_powerset.mp v).trans far_sub)
    (far_remote.shrink (Subset.refl _) (mem_powerset.mp v))


end Gibbs.Dilute
