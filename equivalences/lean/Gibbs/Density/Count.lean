import Gibbs.Density.Injection

/-! # A local linear bound independent of the shape or number of components -/
noncomputable section
open Finset
namespace Gibbs.Density
variable {r s n t l h N R : ℕ} {Λ I W S D U : Region 2} {x y z a : Site 2}
/-- No description by a polygon, or control of the number of corners, is needed. -/
theorem count (w : W ⊆ hood Λ I (t+h) \ hood Λ I t) (k : 0 < h)
    (u : 2*n ≤ t) (z : Site 2) :
    (W ∩ ball z n).card ≤ 4*(4*n+1)*h := by
  have s (x : Site 2) : ∃ p, x ∈ W → Sees (t+h) I x p := by
    by_cases b : x ∈ W
    · obtain ⟨p,v⟩ := orient (mem_sdiff.mp (w b)).1
      exact ⟨p,fun _ => v⟩
    · exact ⟨fun _ => false,fun e => (b e).elim⟩
  choose f g using s
  rw [←labels_card]
  apply card_le_card_of_injOn (code z h f)
  · exact fun _ m => code_mem f k (mem_inter.mp m).2
  · intro x v y e a
    obtain ⟨i,p⟩ := mem_inter.mp v
    obtain ⟨j,q⟩ := mem_inter.mp e
    have d := (mem_ball.mp p).symm.trans (mem_ball.mp q)
    exact identify w g (d.mono (by omega)) i j a

def Thin (W : Region 2) (a L : ℕ) :=
  ∀ z : Site 2, ∀ n : ℕ, 0 < n → n ≤ L → (W ∩ ball z n).card ≤ a*n

lemma thin (w : W ⊆ hood Λ I (t+h) \ hood Λ I t) (k : 0 < h) (u : 2*l ≤ t) :
    Thin W (20*h) l := by
  intro z n p e
  apply (count w k (by omega : 2*n ≤ t) z).trans
  rw [mul_right_comm 20 h n]
  exact Nat.mul_le_mul_right _ (by omega)

end Gibbs.Density
