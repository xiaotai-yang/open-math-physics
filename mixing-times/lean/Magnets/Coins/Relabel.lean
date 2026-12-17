import Magnets.Coins.Project

/-! # Relabeling and projecting independent edge samples -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}
open Filter
variable {α : Type*} [DecidableEq α] {K F G : Finset α} {p q : ℝ}
variable {i : α} {L U : Finset α} {f g : Finset α → ℝ} {A B : Finset α → Prop}

variable {β : Type*} [DecidableEq β] {r : α → β} {T : Finset β} {u : Finset β → ℝ}

lemma expect_image (j : Set.InjOn r K) (p : ℝ) (u : Finset β → ℝ) :
    expect p (K.image r) u = expect p K (fun F => u (F.image r)) := by
  induction K using Finset.induction_on generalizing u with
  | empty => simp [expect_empty]
  | @insert i K m ih =>
    have b : r i ∉ K.image r := by
      intro k
      obtain ⟨x,h,y⟩ := mem_image.mp k
      have v := j (mem_insert_of_mem h) (mem_insert_self _ _) y
      exact m (v ▸ h)
    have l : Set.InjOn r K := j.mono (by exact_mod_cast subset_insert i K)
    rw [image_insert,expect_insert b,expect_insert m,ih l,ih l]
    simp only [image_insert]

lemma compare_image (v : p ∈ Set.Icc (0:ℝ) 1) (j : Set.InjOn r K)
    (k : ∀ F ⊆ K, ∀ G ⊆ T, F.image r ∩ T ⊆ G → f F ≤ u G) :
    expect p K f ≤ expect p T u := by
  let a := fun L : Finset β => K.filter fun i => r i ∈ L
  have z (F : Finset α) (m : F ⊆ K) : a (F.image r) = F := by
    ext i
    constructor
    · intro b
      obtain ⟨l,o⟩ := mem_filter.mp b
      obtain ⟨x,n,h⟩ := mem_image.mp o
      exact (j (m n) l h) ▸ n
    exact fun t => mem_filter.mpr ⟨m t,mem_image_of_mem _ t⟩
  have e : expect p K f = expect p (K.image r) (fun L => f (a L)) := by
    rw [expect_image j]
    exact expect_congr _ fun F m => (congrArg f (z F m)).symm
  rw [e]
  refine expect_compare v fun L _ G h b => k _ (filter_subset _ _) G h ?_
  intro i m
  obtain ⟨x,n,rfl⟩ := mem_image.mp (mem_inter.mp m).1
  exact b (mem_inter.mpr ⟨(mem_filter.mp n).2,(mem_inter.mp m).2⟩)

end Magnets
