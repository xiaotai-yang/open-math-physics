import Gibbs.Tiling.Translate
import Gibbs.Screen.Separated

/-! # Joining lists with smaller scales first -/
noncomputable section
open Finset
namespace Gibbs.Tiling
variable {r s n t l h N R q a b m L w : ℕ} {Λ I W S D U V Z : Region 2}
  {x y z o : Site 2} {p c ε δ : ℝ}
open Screen Pieces Response Density
variable {A : ℕ} {G : Site 2 → Prop} {l₀ l₁ : List (Region 2)}
lemma mem_cover {x : Site 2} : x ∈ cover l₀ ↔ ∃ P ∈ l₀, x ∈ P := by
  induction l₀ with
  | nil => simp [cover]
  | cons P l h => simp [cover,h]

lemma support_append : cover (l₀ ++ l₁) = cover l₀ ∪ cover l₁ := by
  ext x
  simp only [mem_cover,mem_union,List.mem_append]
  aesop

lemma join (p : Separated A b N L G l₀)
    (k : Separated A b N n G l₁) (w : L ≤ n)
    (g : Apart (b*L) (cover l₀) (cover l₁)) : Separated A b N n G (l₀ ++ l₁) := by
  induction p with
  | nil => exact k
  | @cons P l x s h z a u y d v _ ih =>
    rw [cover] at g
    refine .cons h z a (u.trans w) y d ?_ (ih ?_)
    · intro i e j t
      change j ∈ cover (l ++ l₁) at t
      rw [support_append] at t
      rcases mem_union.mp t with f | f
      · exact v _ e _ f
      · exact fun p => g _ (mem_union_left _ e) _ f (p.mono (Nat.mul_le_mul_left _ u))
    · exact fun _ m _ t => g _ (mem_union_right _ m) _ t

lemma extend (k : W ⊆ V) : hood U W r ⊆ hood U V r := by
  intro x v
  obtain ⟨u,y,h,n⟩ := mem_hood.mp v
  exact mem_hood.mpr ⟨u,y,k h,n⟩

end Gibbs.Tiling
