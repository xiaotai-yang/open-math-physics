import Gibbs.Dilute.Components
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # The exact component deletion identity -/
noncomputable section
open Finset
namespace Gibbs.Dilute
variable {α : Type} [DecidableEq α] {G : Graph α} {S T U A B C : Finset α} {x y : α}

open scoped Classical
def roots (G : Graph α) (S : Finset α) (x : α) :=
  S.powerset.filter fun A => Linked G A ∧ x ∈ A

def far (G : Graph α) (S C : Finset α) := S.filter fun y => ∀ x ∈ C, ¬ G.edge x y

lemma mem_roots : C ∈ roots G S x ↔ C ⊆ S ∧ Linked G C ∧ x ∈ C := by
  simp only [roots,mem_filter,mem_powerset]

omit [DecidableEq α] in
lemma far_sub : far G S C ⊆ S := filter_subset _ _

omit [DecidableEq α] in
lemma far_remote : Remote G C (far G S C) :=
  fun x a _ b => (mem_filter.mp b).2 x a

omit [DecidableEq α] in
lemma sub_far : A ⊆ far G S C ↔ A ⊆ S ∧ Remote G C A :=
  ⟨fun u => ⟨u.trans far_sub,far_remote.shrink (Subset.refl _) u⟩,
   fun ⟨u,h⟩ _ a => mem_filter.mpr ⟨u a,fun _ b => h _ b _ a⟩⟩

lemma far_erase (a : x ∈ C) : far G S C ⊆ S.erase x := by
  intro y b
  refine mem_erase.mpr ⟨?_,far_sub b⟩
  rintro rfl
  exact far_remote _ a _ b (G.self _)

def Z {β : Type*} [AddCommMonoid β] (w : Finset α → β) (S : Finset α) :=
  ∑ U ∈ S.powerset, w U

variable {β : Type*} [AddCommMonoid β] (w : Finset α → β)

omit [DecidableEq α] in
@[simp] lemma Z_empty : Z w ∅ = w ∅ := by simp [Z]

theorem deletion :
    ∑ U ∈ S.powerset with x ∈ U, w U =
    ∑ C ∈ roots G S x, ∑ V ∈ (far G S C).powerset, w (C ∪ V) := by
  rw [sum_sigma' (σ := fun _ => Finset α)]
  symm
  apply sum_bij (fun p _ => p.1 ∪ p.2)
  · rintro ⟨C,V⟩ a
    obtain ⟨c,v⟩ := mem_sigma.mp a
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_roots.mp c).1
      (mem_powerset.mp v |>.trans far_sub)), mem_union_left _ (mem_roots.mp c).2.2⟩
  · rintro ⟨C,V⟩ a ⟨D,W⟩ b (e : C ∪ V = D ∪ W)
    obtain ⟨c,v⟩ := mem_sigma.mp a
    obtain ⟨d,w'⟩ := mem_sigma.mp b
    obtain ⟨_,l,i⟩ := mem_roots.mp c
    obtain ⟨_,k,j⟩ := mem_roots.mp d
    have p := (sub_far.mp (mem_powerset.mp v)).2
    have q := (sub_far.mp (mem_powerset.mp w')).2
    have h : Piece G (C ∪ V) C := ⟨subset_union_left,p.closed,l⟩
    have g : Piece G (C ∪ V) D := by rw [e]; exact ⟨subset_union_left,q.closed,k⟩
    cases h.unique g i j
    cases (union_sdiff_cancel_left p.disjoint).symm.trans
      ((congrArg (· \ C) e).trans (union_sdiff_cancel_left q.disjoint))
    rfl
  · intro U h
    obtain ⟨s,u⟩ := mem_filter.mp h
    obtain ⟨C,⟨v,c,l⟩,a⟩ := piece G u
    exact ⟨⟨C,U \ C⟩,mem_sigma.mpr ⟨mem_roots.mpr ⟨v.trans (mem_powerset.mp s),l,a⟩,
      mem_powerset.mpr (sub_far.mpr ⟨sdiff_subset.trans (mem_powerset.mp s),c.remote⟩)⟩,
      union_sdiff_of_subset v⟩
  · exact fun _ _ => rfl

lemma split_Z (x : α) (S : Finset α) :
    Z w S = Z w (S.erase x) + ∑ U ∈ S.powerset with x ∈ U, w U := by
  have eq : (S.erase x).powerset = S.powerset.filter fun U => x ∉ U := by
    ext U
    simp only [mem_powerset,mem_filter,subset_erase]
  rw [Z,Z,eq,add_comm,sum_filter_add_sum_filter_not]

theorem peel (G : Graph α) (x : α) (S : Finset α) :
    Z w S = Z w (S.erase x) + ∑ C ∈ roots G S x,
      ∑ V ∈ (far G S C).powerset, w (C ∪ V) := by
  rw [split_Z w x,deletion]


end Gibbs.Dilute
