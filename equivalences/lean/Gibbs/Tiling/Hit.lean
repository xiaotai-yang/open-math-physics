import Gibbs.Tiling.Offset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counting the translations that include each candidate site -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
def hit (W : Region 2) (n q : ℕ) (o : Site 2) :=
  W.filter fun x => o ∈ (ball x n).image (offset q)

lemma mem_hit : x ∈ hit W n q o ↔ x ∈ W ∧ ∃ z, Near n x z ∧ offset q z = o := by
  simp only [hit,mem_filter,mem_image,mem_ball]

lemma hit_subset : hit W n q o ⊆ W := filter_subset _ _

lemma hit_mono (h : n ≤ m) : hit W n q o ⊆ hit W m q o := by
  intro x v
  obtain ⟨k,z,u,b⟩ := mem_hit.mp v
  exact mem_hit.mpr ⟨k,z,u.mono h,b⟩

lemma count (k : 2*n < q) (W : Region 2) :
    ∑ o ∈ offsets q, (hit W n q o).card = W.card * (2*n+1)^2 := by
  simp only [hit,card_filter]
  rw [sum_comm]
  have h (x : Site 2) : (offsets q).filter
      (fun z => z ∈ (ball x n).image (offset q)) = (ball x n).image (offset q) := by
    ext z
    rw [mem_filter]
    exact and_iff_right_of_imp (fun u => by
      obtain ⟨y,-,rfl⟩ := mem_image.mp u
      exact offset_mem (by omega) _)
  have e (x : Site 2) : ∑ o ∈ offsets q, (if o ∈ (ball x n).image (offset q) then 1 else 0) =
      (2*n+1)^2 := by
    rw [←card_filter,h,card_image_of_injOn (same_square k x),ball_card]
  simp only [e,sum_const,smul_eq_mul]

end Gibbs.Tiling
