import Gibbs.Open3.Array

/-! # Number of marked columns versus the boundary size -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gluing Gibbs.Gauge Gibbs.Dilute
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d n T r : ℕ} {S : Slab d} {Λ A B E F P C X Y : Region d}
  {x y z : Site d} {Q : Bath.Index d}
namespace Slab

variable {U : Slab d}

open Gibbs.Loop (Frame axes)
variable {ξ : Frame d} {L : ℕ} {p p' : ℕ × ℕ}

lemma post_degree (ξ : Frame d) (T n : ℕ) (p : ℕ × ℕ) :
    degree (axes ξ) (post ξ T n p) = 1 := by
  simp [degree,axes,filter_insert,filter_singleton,placement_even]

lemma post_valid (ξ : Frame d) (T : ℕ) (v : height n ≤ L)
    (u : p ∈ (range (slots T n L)) ×ˢ (range (slots T n L))) :
    isEdge (physical ξ n L).grid (physical ξ n L).dirs (post ξ T n p) := by
  obtain ⟨i,j⟩ := mem_product.mp u
  have a := mem_range.mp i
  have b := mem_range.mp j
  have h := complete_box ξ v
  let S := physical ξ n L
  refine ⟨?_,post_degree ..⟩
  intro l
  by_cases o : l = ξ.k
  · subst l
    rw [post_k]
    exact Or.inr (first_layer h)
  by_cases f : l = ξ.i
  · subst l
    rw [post_i]
    have w := placement_range (T := T) (n := n) a
    refine Or.inl ⟨⟨placement_even ..,?_⟩,not_false⟩
    change S.lip S.F.i ≤ _ ∧ _ ≤ S.top S.F.i
    rw [S.low_i,S.high_i]
    exact ⟨(Int.natCast_nonneg _).trans w.1,by simp only [S,physical,Pi.zero_apply];omega⟩
  by_cases g : l = ξ.j
  · subst l
    rw [post_j]
    have w := placement_range (T := T) (n := n) b
    refine Or.inl ⟨⟨placement_even ..,?_⟩,not_false⟩
    change S.lip S.F.j ≤ _ ∧ _ ≤ S.top S.F.j
    rw [S.low_j,S.high_j]
    exact ⟨(Int.natCast_nonneg _).trans w.1,by simp only [S,physical,Pi.zero_apply];omega⟩
  apply Or.inl
  simp [Line.free,Line.vertex,Line.allows,post,grid,lip,top,physical,f,g,o,dirs,axes]

lemma layout (ξ : Frame d) (T : ℕ) (i : height n ≤ L) :
    Layout (physical ξ n L) T n (posts ξ T n (slots T n L)) := by
  refine ⟨rfl,complete_box ξ i,?_,?_,?_,?_⟩
  · intro x j
    obtain ⟨p,u,rfl⟩ := mem_image.mp j
    exact post_valid ξ T i u
  · intro x j
    obtain ⟨p,_,rfl⟩ := mem_image.mp j
    exact post_k ..
  · intro x j
    obtain ⟨p,u,rfl⟩ := mem_image.mp j
    have t := (placement_range (T := T) (n := n)
      (mem_range.mp (mem_product.mp u).1)).1
    rw [stride_eq] at t
    change (0:ℤ) + buffer T n + 4 < post ξ T n p ξ.i
    rw [post_i,buffer]
    omega
  intro x j y k m e
  obtain ⟨p,_,rfl⟩ := mem_image.mp j
  obtain ⟨v,_,rfl⟩ := mem_image.mp k
  exact m (congrArg _ (post_unique e))

lemma side_card (S : Slab d) : (S.side S.edges).card ≤ S.w + 1 := by
  let f := fun x : Site d => (x S.F.j - S.y S.F.j).toNat
  have j : ∀ x ∈ S.side S.edges, S.y S.F.j ≤ x S.F.j ∧ x S.F.j ≤ S.y S.F.j + S.w :=
    fun _ i => mem_cube.mp ((S.checks S.edges).inside ((S.checks S.edges).sub _ i)) S.F.j
  have w : Set.InjOn f (S.side S.edges) := by
    intro x i y k m
    have a := (S.sheet_read (full S).pins (Subset.refl _) (by decide : (1:ℤ)%2=1)).mp i
    have b := (S.sheet_read (full S).pins (Subset.refl _) (by decide : (1:ℤ)%2=1)).mp k
    funext l
    by_cases h : l ∈ S.dirs
    · simp only [dirs,axes,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact a.2.1.trans b.2.1.symm
      · have := j _ i
        have := j _ k
        unfold f at m
        omega
      exact a.2.2.trans b.2.2.symm
    rw [extra_zero a.1.1 h,extra_zero b.1.1 h]
  rw [← card_image_of_injOn w,← card_range (S.w+1)]
  apply card_le_card
  intro z i
  obtain ⟨x,p,rfl⟩ := mem_image.mp i
  have := j _ p
  apply mem_range.mpr
  unfold f
  omega

end Slab
end Gibbs.Open3
