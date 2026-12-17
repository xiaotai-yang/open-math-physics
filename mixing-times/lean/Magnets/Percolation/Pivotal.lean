import Magnets.Percolation.Doors
import Magnets.Coins.Growth

/-!
# Pivotal edges from the unexplored side
Explore from the target set W. On failure, every door of the cluster
of x in the unexplored set would connect x to W if opened.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Percolation
variable {I Q W U V T : Region d} {F G K L : Finset (Edge d)}
  {p q a b z : ℝ} {n r : ℕ}

def connects (W : Region d) (x : Site d) (F : Finset (Edge d)) :=
  ∃ y ∈ W, linked F x y
def quiet (Λ W : Region d) (F : Finset (Edge d)) := Λ \ reach Λ F W

lemma connects_mono (W : Region d) (x : Site d) (F G : Finset (Edge d))
    (a : F ⊆ G) (h : connects W x F) : connects W x G := by
  obtain ⟨y,w,k⟩ := h
  exact ⟨y,w,linked_mono a k⟩

lemma hit_iff (a : x ∈ Λ) : connects W x F ↔ x ∈ reach Λ F W := by
  rw [mem_reach]
  exact ⟨fun ⟨y,v,k⟩ => ⟨a,y,v,linked_symm k⟩,fun ⟨_,y,v,k⟩ => ⟨y,v,linked_symm k⟩⟩

lemma safe_iff (a : x ∈ Λ) : x ∈ quiet Λ W F ↔ ¬ connects W x F := by
  rw [hit_iff a,quiet,mem_sdiff,and_iff_right a]

lemma quiet_sub (u : W ⊆ Λ) (F : Finset (Edge d)) : quiet Λ W F ⊆ Λ \ W :=
  sdiff_subset_sdiff (Subset.refl _) (seeds u F)

lemma pivot_at (k : linked F x y) {v : Site d} (m : v ∈ reach Λ F W)
    (u : stepIn (insert e F) y v) :
    connects W x (insert e F) := by
  obtain ⟨_,w,l,h⟩ := mem_reach.mp m
  exact ⟨w,l,((linked_mono (subset_insert e F) k).tail u).trans
    (linked_mono (subset_insert e F) (linked_symm h))⟩

lemma pivot (u : Internal Λ K) (p : e ∈ doors (quiet Λ W F) x K F) :
    connects W x (insert e F) := by
  obtain ⟨k,b,c⟩ := mem_doors.mp p
  rcases c with v|v
  · have h : e.2 ∈ reach Λ F W := by
      by_contra a
      apply b
      exact insert_subset (cluster_sub v)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨u e k (right_in _),a⟩))
    exact pivot_at (linked_mono inside_sub (mem_cluster.mp v).2) h (.inl (mem_insert_self _ _))
  have h : e.1 ∈ reach Λ F W := by
    by_contra a
    apply b
    exact insert_subset (mem_sdiff.mpr ⟨u e k (left_in _),a⟩)
      (singleton_subset_iff.mpr (cluster_sub v))
  exact pivot_at (linked_mono inside_sub (mem_cluster.mp v).2) h (.inr (mem_insert_self _ _))

lemma pivotal_count (u : Internal Λ K) (a : ¬ connects W x F) :
    ((doors (quiet Λ W F) x K F).card:ℝ) ≤ score K (connects W x) F := by
  rw [score,rise]
  simp only [flag_no a,sub_zero]
  have w (e) (m : e ∈ K) : (if Door (quiet Λ W F) (cluster (quiet Λ W F) F x) e
      then (1:ℝ) else 0) ≤ flag (connects W x (insert e F)) := by
    split
    · next h => exact (flag_yes (pivot u (mem_doors.mpr ⟨m,h⟩))).ge
    unfold flag
    split <;> simp
  simpa only [sum_boole,doors] using sum_le_sum w

end Percolation
end Magnets
