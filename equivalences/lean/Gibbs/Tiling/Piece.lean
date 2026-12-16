import Gibbs.Tiling.Order

/-! # Taking only the neighborhoods of occupied layer sites -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
def piece (U W : Region 2) (r n : ℕ) (z : Site 2) :=
  hood U (W ∩ ball z n) r

def factor (a r : ℕ) := max 4 (a * (2*r+1)^2)

lemma near_center (k : x ∈ piece U W r n z) : Near (n+r) z x := by
  obtain ⟨-,y,h,v⟩ := mem_hood.mp k
  exact (mem_ball.mp (mem_inter.mp h).2).trans v

lemma diameter (a : ℕ) (w : r ≤ n) (z : Site 2) :
    Small (piece U W r n z) (factor a r*n) := by
  intro x h y k
  have p := (near_center h).symm.trans (near_center k)
  exact p.mono (le_trans (by omega : n+r+(n+r) ≤ 4*n)
    (Nat.mul_le_mul_right n (le_max_left _ _)))

lemma size (h : Thin W a n) (k : 0 < n) (z : Site 2) :
    (piece U W r n z).card ≤ factor a r*n := by
  apply (hood_card _ _ _).trans
  apply (Nat.mul_le_mul_right _ (h z n k le_rfl)).trans
  rw [mul_right_comm a n]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)

lemma apart_piece (s : offset (period b n) x = offset (period b n) y) (e : x ≠ y)
    (k : 0 < n) (w : r ≤ n) : Apart (b*n) (piece U W r n x) (piece U W r n y) := by
  intro i h j g p
  apply e
  refine unique s (((near_center h).trans p).trans (near_center g).symm) ?_
  rw [period,add_mul]
  omega

lemma included (v : offset q z = o) : piece U W r n z ⊆ hood U (hit W n q o) r := by
  apply extend
  intro x h
  obtain ⟨k,m⟩ := mem_inter.mp h
  exact mem_hit.mpr ⟨k,z,(mem_ball.mp m).symm,v⟩

end Gibbs.Tiling
