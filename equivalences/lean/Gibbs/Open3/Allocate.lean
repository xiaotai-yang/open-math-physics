import Gibbs.Open3.NearPrice

/-!
# Estimating a partial sum by completing disjoint patches

Complete all selected patches before taking absolute values. The terms
added in this way are charged to the single global tail. Every remaining
nonzero entry has either a nearby defect or a cheap field-free bound.
-/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Open3
variable {α β : Type} [DecidableEq α] [DecidableEq β] {B : Finset β}
  {S T U V A : Finset α} {f g : α → ℝ} {D : β → Finset α} {t : β → ℝ}
  {b c e : ℝ}

omit [DecidableEq α] in
lemma pay_subset (u : U ⊆ S) (v : ∀ x ∈ U, |f x| ≤ g x)
    (h : ∀ x ∈ S, 0 ≤ g x) (s : ∑ x ∈ S, g x ≤ c) :
    |∑ x ∈ U, f x| ≤ c :=
  (abs_sum_le_sum_abs ..).trans ((sum_le_sum v).trans
    ((sum_le_sum_of_subset_of_nonneg u (fun _ i _ => h _ i)).trans s))

lemma pay_difference (j : V ⊆ S) (h : U ⊆ V ∪ T)
    (w : ∀ E ⊆ T, |∑ x ∈ E, f x| ≤ e)
    (p : ∀ E ⊆ S,
      E ⊆ V \ U → ∑ x ∈ E, f x ≤ b) :
    ∑ x ∈ V, f x ≤ (∑ x ∈ U, f x) + b + e := by
  have l : U \ V ⊆ T := by
    intro x k
    obtain ⟨m,n⟩ := mem_sdiff.mp k
    exact (mem_union.mp (h m)).resolve_left n
  have k := (abs_le.mp (w _ l)).1
  have a := p (V \ U) (sdiff_subset.trans j) (Subset.refl _)
  have r := sum_sdiff (f := f) (inter_subset_left : U ∩ V ⊆ U)
  have s := sum_sdiff (f := f) (inter_subset_right : U ∩ V ⊆ V)
  rw [show U \ (U ∩ V) = U \ V by ext; simp only [mem_sdiff,mem_inter];tauto] at r
  rw [show V \ (U ∩ V) = V \ U by ext; simp only [mem_sdiff,mem_inter];tauto] at s
  linarith

omit [DecidableEq α] in
lemma pay_two {p q : α → Prop} (u : ∀ x ∈ S, f x ≠ 0 → p x ∨ q x)
    (l : ∀ E ⊆ S, (∀ x ∈ E, p x) → ∑ x ∈ E, f x ≤ b)
    (r : ∀ E ⊆ S, (∀ x ∈ E, q x) → ∑ x ∈ E, f x ≤ c) :
    ∑ x ∈ S, f x ≤ b + c := by
  let W := S.filter (fun x => f x ≠ 0)
  have k : ∑ x ∈ W, f x = ∑ x ∈ S, f x :=
    sum_subset (filter_subset ..) fun x i j => by
      by_contra a
      exact j (mem_filter.mpr ⟨i,a⟩)
  rw [← k,← sum_filter_add_sum_filter_not W p]
  refine add_le_add (l _ ((filter_subset ..).trans (filter_subset ..))
    (fun _ i => (mem_filter.mp i).2))
    (r _ ((filter_subset ..).trans (filter_subset ..)) ?_)
  intro x i
  obtain ⟨a,z⟩ := mem_filter.mp i
  exact (u _ (mem_filter.mp a).1 (mem_filter.mp a).2).resolve_left z

omit [DecidableEq β] in
theorem allocate {p q : α → Prop} (s : S = V ∪ T)
    (k : ∀ y ∈ B, D y ⊆ S) (d : (B : Set β).PairwiseDisjoint D)
    (cost : ∀ y ∈ B, ∑ x ∈ D y, f x ≤ t y)
    (u : ∀ x ∈ V, f x ≠ 0 → (∀ y ∈ B, x ∉ D y) → p x ∨ q x)
    (l : ∀ E ⊆ S, (∀ x ∈ E, p x) → ∑ x ∈ E, f x ≤ b)
    (r : ∀ E ⊆ S, (∀ x ∈ E, q x) → ∑ x ∈ E, f x ≤ c)
    (w : ∀ E ⊆ T, |∑ x ∈ E, f x| ≤ e) :
    ∑ x ∈ V, f x ≤ (∑ y ∈ B, t y) + (b+c) + e := by
  have k' : B.biUnion D ⊆ S := biUnion_subset.mpr k
  have j : V ⊆ S := s.symm ▸ subset_union_left
  have a : (∑ x ∈ B.biUnion D, f x) ≤ ∑ y ∈ B, t y := by
    rw [sum_biUnion d]
    exact sum_le_sum cost
  apply le_trans _ (add_le_add_left (add_le_add_left a (b+c)) e)
  apply pay_difference j (k'.trans s.le) w
  intro E i m
  apply pay_two (p := p) (q := q) _ (fun A l' => l _ (l'.trans i))
    (fun A r' => r _ (r'.trans i))
  intro x j z
  obtain ⟨a,v⟩ := mem_sdiff.mp (m j)
  exact u _ a z fun y b c => v (mem_biUnion.mpr ⟨y,b,c⟩)

end Gibbs.Open3
