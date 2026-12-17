import Magnets.Rare.Intervals

/-! # Avoiding independent rectangular events -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

namespace Rare
open MeasureTheory
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  {K L U : Finset α} {s : Finset ι} {l : ι → Finset α}
  {δ p a : ℝ} {w : α → ℝ}


def avoid (K : Finset α) (s : Finset ι) (l : ι → Finset α) (w : α → ℝ) (δ : ℝ) :=
  {x | ∀ i ∈ s, x ∉ window K (l i) w δ}

omit [DecidableEq ι] in
lemma avoid_measurable (K : Finset α) (s : Finset ι) (l : ι → Finset α) (w : α → ℝ) (δ : ℝ) :
    MeasurableSet (avoid K s l w δ) := by
  have : avoid K s l w δ = ⋂ i ∈ s, (window K (l i) w δ)ᶜ := by
    ext; simp [avoid]
  rw [this]
  exact MeasurableSet.biInter s.countable_toSet (fun i _ => (window_measurable _ _ _ _).compl)

theorem avoid_from (h : 0 ≤ δ) (b : ∀ i ∈ K, |w i|+δ ≤ 1)
    (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j))
    (u : U ⊆ K) (z : ∀ i ∈ s, Disjoint U (l i)) :
    (draws K).real (window K U w δ ∩ avoid K s l w δ) =
      δ^U.card * ∏ i ∈ s, (1-δ^(l i).card) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    have : avoid K ∅ l w δ = Set.univ := by ext; simp [avoid]
    rw [this,Set.inter_univ,prod_empty,mul_one]
    exact window_prob u h (fun i r => b _ (u r))
  | @insert i s e ih =>
    have t : l i ⊆ K := k i (mem_insert_self _ _)
    have r : Disjoint U (l i) := z i (mem_insert_self _ _)
    have k' : ∀ j ∈ s, l j ⊆ K := fun j m => k j (mem_insert_of_mem m)
    have v' : ∀ j ∈ s, ∀ a ∈ s, j ≠ a → Disjoint (l j) (l a) :=
      fun j m a n => v j (mem_insert_of_mem m) a (mem_insert_of_mem n)
    have y : ∀ j ∈ s, Disjoint U (l j) := fun j m => z j (mem_insert_of_mem m)
    have p := ih k' v' (union_subset u t) (fun j m => disjoint_union_left.mpr
      ⟨y j m,v _ (mem_insert_self _ _) _ (mem_insert_of_mem m) (ne_of_mem_of_not_mem m e).symm⟩)
    have a : window K U w δ ∩ avoid K (insert i s) l w δ =
        (window K U w δ ∩ avoid K s l w δ) \
          (window K (U ∪ l i) w δ ∩ avoid K s l w δ) := by
      ext
      simp only [window_union,Set.mem_diff,Set.mem_inter_iff,avoid,Set.mem_setOf_eq,
        forall_mem_insert]
      tauto
    have g : window K (U ∪ l i) w δ ∩ avoid K s l w δ ⊆
        window K U w δ ∩ avoid K s l w δ := by
      rw [window_union]; exact Set.inter_subset_inter Set.inter_subset_left Set.Subset.rfl
    rw [a,measureReal_diff g ((window_measurable _ _ _ _).inter (avoid_measurable _ _ _ _ _)),
      ih k' v' u y,p,card_union_of_disjoint r,pow_add,prod_insert e]
    ring

lemma avoid_prob (h : 0 ≤ δ) (b : ∀ i ∈ K, |w i|+δ ≤ 1)
    (k : ∀ i ∈ s, l i ⊆ K)
    (v : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (l i) (l j)) :
    (draws K).real (avoid K s l w δ) = ∏ i ∈ s, (1-δ^(l i).card) := by
  have : window K ∅ w δ = Set.univ := by ext; simp [mem_window]
  simpa [this] using avoid_from h b k v (empty_subset K) (fun _ _ => disjoint_empty_left _)

end Rare
end Magnets
