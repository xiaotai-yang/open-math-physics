import Gibbs.Open3.NearPrice
import Gibbs.Open3.Connected

/-! # Charges by location and by total mass -/
noncomputable section
open Finset Real Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Open3.Gas
variable {α : Type} [DecidableEq α] {d R L D : ℕ} {loc : α → Site d}
  {S : Finset α} {P : Finset (Finset α)} {X Λ : Region d} {a n C : ℝ}
  {T : Finset (Finset (Finset α))} {x : Site d}

lemma footprint_in (h : ∀ x ∈ S, loc x ∈ Λ) (i : P ∈ clusters loc R L S) :
    footprint loc P ⊆ Λ :=
  fun _ j => by
    obtain ⟨y,v,rfl⟩ := mem_image.mp j
    exact h _ (flat_sub (mem_chunks.mp i).1 v)

lemma populated (i : P ∈ clusters loc R L S) : (footprint loc P).Nonempty := by
  obtain ⟨u,v⟩ := mem_chunks.mp i
  obtain ⟨A,j⟩ := v.1
  obtain ⟨x,k⟩ := (mem_chunks.mp (u j)).2.1
  exact ⟨loc x,mem_image_of_mem _ (mem_flat.mpr ⟨A,j,k⟩)⟩

lemma reaches_of_mem (u : x ∈ footprint loc P) (v : x ∈ X) :
    Reaches (hits loc L X) P := by
  obtain ⟨a,i,rfl⟩ := mem_image.mp u
  obtain ⟨A,j,k⟩ := mem_flat.mp i
  exact ⟨A,j,loc a,v,a,k,near_self _ _⟩

namespace Parameters
variable (g : Parameters d R L)

lemma on_site (h : Sparse loc S) (x : Site d) :
    ∑ P ∈ clusters loc R L S with x ∈ footprint loc P,
      g.majorant P * exp (g.a * count P) ≤ 1 := by
  have e := g.incident h {x}
  rw [card_singleton,Nat.cast_one,mul_one] at e
  refine le_trans ?_ (e.trans g.small)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    mul_nonneg (g.majorant_nonneg _) (exp_pos _).le)
  exact fun _ j => mem_filter.mpr ⟨(mem_filter.mp j).1,reaches_of_mem (mem_filter.mp j).2
    (mem_singleton_self _)⟩

theorem nearby (h : Sparse loc S) (v : ∀ x ∈ S, loc x ∈ Λ) (p : 1 ≤ g.a)
    (c : Toll d D C) (u : T ⊆ clusters loc R L S)
    (j : ∀ P ∈ T, ReachesSet (footprint loc) count D X P) :
    ∑ P ∈ T, g.majorant P ≤ C * X.card :=
  c.near p (fun _ i => footprint_in v i) (fun _ _ => g.majorant_nonneg _)
    (fun _ _ => g.on_site h _) u j

theorem total_tail (h : Sparse loc S) (v : ∀ x ∈ S, loc x ∈ Λ)
    (p : a ≤ g.a) (u : T ⊆ clusters loc R L S) (j : ∀ P ∈ T, n ≤ (count P : ℝ)) :
    ∑ P ∈ T, g.majorant P * exp (a*count P) ≤ exp (-(g.a-a)*n) * Λ.card := by
  have e := (g.tail h p n Λ).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Nat.cast_nonneg _) g.small) (exp_pos _).le)
  refine le_trans ?_ e
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
    mul_nonneg (g.majorant_nonneg _) (exp_pos _).le)
  intro P i
  obtain ⟨x,k⟩ := populated (u i)
  exact mem_filter.mpr ⟨u i,reaches_of_mem k (footprint_in v (u i) k),j P i⟩

theorem total_tail' (h : Sparse loc S) (v : ∀ x ∈ S, loc x ∈ Λ)
    (u : T ⊆ clusters loc R L S) (j : ∀ P ∈ T, n ≤ (count P : ℝ)) :
    ∑ P ∈ T, g.majorant P ≤ exp (-g.a*n) * Λ.card := by
  simpa using g.total_tail h v g.decay u j

end Parameters
end Gibbs.Open3.Gas
