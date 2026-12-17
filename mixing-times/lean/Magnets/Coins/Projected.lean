import Magnets.Coins.Relabel

/-! # Testing one event against an event on a projection of the edge keys -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

variable {β : Type*} [DecidableEq β] {r : β → α}
  {T : Finset β} {C : Finset β → Prop}

lemma projected_le (v : p ∈ Set.Icc (0:ℝ) 1) (j : Set.InjOn r T)
    (k : ∀ F ⊆ K, ∀ G ⊆ T, F ∩ T.image r ⊆ G.image r → A F → C G) :
    chance p K A ≤ chance p T C := by
  classical
  let f := fun G : Finset α => if C (T.filter fun i => r i ∈ G) then (1:ℝ) else 0
  have t : chance p T C = expect p (T.image r) f := by
    rw [expect_image j]
    exact expect_congr _ fun G m => by
      have a : (T.filter fun i => r i ∈ G.image r) = G := by
        ext i
        constructor
        · intro n
          obtain ⟨l,o⟩ := mem_filter.mp n
          obtain ⟨x,s,h⟩ := mem_image.mp o
          exact (j (m s) l h) ▸ s
        exact fun b => mem_filter.mpr ⟨m b,mem_image_of_mem _ b⟩
      simp only [f,a]
  rw [t]
  refine expect_compare v fun F m G _ h => ?_
  have y := k F m _ (filter_subset (fun i => r i ∈ G) T) (by
    intro i l
    obtain ⟨x,s,rfl⟩ := mem_image.mp (mem_inter.mp l).2
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨s,h l⟩,rfl⟩)
  unfold f
  split_ifs with a c
  · exact le_rfl
  · exact (c (y a)).elim
  · exact zero_le_one
  exact le_rfl

end Magnets
