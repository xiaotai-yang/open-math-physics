import Gibbs.Padding.Layer

/-! # Bound the number of incident fields uniformly in the recursion depth -/
noncomputable section
open Matrix Finset Gibbs.Physical Gibbs.Terminals Gibbs.Noisy
open scoped Matrix.Norms.L2Operator Classical
namespace Gibbs.Padding
variable {k : ℕ} {Λ : Region 2} {x : Site 2} {K δ t : ℝ}
  {r : Bits (ends k)} {A : Finset ↥(ends k)} {v w : ↥(ends k) → ℂ}
lemma small (i : ↥(ends k)) : Small (site i) 0 := by
  intro x h y u
  rw [mem_singleton.mp h,mem_singleton.mp u]
  exact near_self _ _

lemma small_pair (i : ↥(ends k)) : Small (pair i) 1 := by
  intro x h y u
  rcases mem_insert.mp h with rfl|a
  · rcases mem_insert.mp u with rfl|b
    · exact near_self _ _
    rw [mem_singleton.mp b]
    exact (pair_near i h).symm
  rw [mem_singleton.mp a]
  exact pair_near i u

lemma single_count (k : ℕ) (x : Site 2) :
    (univ.filter fun i : ↥(ends k) => x ∈ site i).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro a b h u
  exact Subtype.ext ((mem_singleton.mp (mem_filter.mp h).2).symm.trans
    (mem_singleton.mp (mem_filter.mp u).2))

lemma pair_count (k : ℕ) (x : Site 2) :
    (univ.filter fun i : ↥(ends k) => x ∈ pair i).card ≤ 9 := by
  have t : (ball x 1).card = 9 := ball_card ..
  rw [← t]
  apply card_le_card_of_injOn Subtype.val
  · intro i h
    exact mem_ball.mpr (pair_near i (mem_filter.mp h).2).symm
  exact Subtype.val_injective.injOn

end Gibbs.Padding
