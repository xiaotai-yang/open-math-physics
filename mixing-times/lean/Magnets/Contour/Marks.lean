import Magnets.Contour.Potential

/-! # A minimal cut is determined by a binary mark on its neighborhood -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

variable {Λ : Region d} {E : Finset (Edge d)} {x y : Site d} {e : Edge d}

namespace Contour
variable {a z : Site d} {n k m : ℕ} {σ τ : Site d → Bool}
  {C D A B M V : Finset (Edge d)} {i j : Fin d} {b c : Bool}

def Minimal (Λ : Region d) (C : Finset (Edge d)) :=
  C.Nonempty ∧ (∃ σ, walls Λ σ = C) ∧
    ∀ τ, walls Λ τ ⊆ C → (walls Λ τ).Nonempty → C ⊆ walls Λ τ

lemma Minimal.sub (p : Minimal Λ C) : C ⊆ axial Λ := by
  obtain ⟨σ,rfl⟩ := p.2.1
  exact wall_sub

theorem minimal_subset (h : (walls Λ σ).Nonempty) :
    ∃ C ⊆ walls Λ σ, Minimal Λ C := by
  classical
  let A := (walls Λ σ).powerset.filter fun C => C.Nonempty ∧ ∃ τ, walls Λ τ = C
  have i : walls Λ σ ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,σ,rfl⟩
  obtain ⟨C,m,j⟩ := exists_min_image A card ⟨_,i⟩
  obtain ⟨k,v,b⟩ := mem_filter.mp m
  have l := mem_powerset.mp k
  refine ⟨C,l,v,b,?_⟩
  intro τ r t
  exact (eq_of_subset_of_card_le r
    (j _ (mem_filter.mpr ⟨mem_powerset.mpr (r.trans l),t,τ,rfl⟩))).ge

def squareBox (x : Site d) (r : ℕ) := ball x r ×ˢ ball x r
def around (C : Finset (Edge d)) := C.biUnion fun e => squareBox e.1 4
def stencil (d : ℕ) := (9^d)^2

lemma around_size (C : Finset (Edge d)) : (around C).card ≤ C.card * stencil d := by
  apply card_biUnion_le_card_mul
  intro e _
  rw [squareBox,card_product,ball_card,stencil,sq]

lemma around_root (C : Finset (Edge d)) (h : C ⊆ axial Λ) : C ⊆ around C := by
  intro e m
  exact mem_biUnion.mpr ⟨e,m,mem_product.mpr ⟨mem_ball.mpr (near_self _ _),
    mem_ball.mpr ((axial_short Λ e (h m)).mono (by decide))⟩⟩

def Marked (C M : Finset (Edge d)) := C ⊆ M ∧ M ∩ around C ⊆ C

lemma neighborhood (k : (C ∩ D ∩ squareBox x 2).Nonempty) : squareBox x 2 ⊆ around D := by
  obtain ⟨e,m⟩ := k
  obtain ⟨b,l⟩ := mem_inter.mp m
  have a := (mem_ball.mp (mem_product.mp l).1).symm
  intro f j
  obtain ⟨u,v⟩ := mem_product.mp j
  exact mem_biUnion.mpr ⟨e,(mem_inter.mp b).2,mem_product.mpr
    ⟨mem_ball.mpr (a.trans (mem_ball.mp u)),mem_ball.mpr (a.trans (mem_ball.mp v))⟩⟩

lemma Flat.of_local (h : ∀ x, ∃ B : Finset (Edge d), Flat Λ B ∧
    ∀ e ∈ squareBox x 2, e ∈ C ↔ e ∈ B) : Flat Λ C := by
  intro w x z y i j k l
  obtain ⟨B,p,v⟩ := h w
  have a := axial_short Λ _ i
  have b := axial_short Λ _ j
  have s := mem_ball.mpr (near_self w 2)
  have t : x ∈ ball w 2 := mem_ball.mpr (a.mono (by decide))
  have r : z ∈ ball w 2 := mem_ball.mpr (b.mono (by decide))
  have u : y ∈ ball w 2 := mem_ball.mpr (a.trans (axial_short Λ _ k))
  have g {x y} (m : x ∈ ball w 2) (n : y ∈ ball w 2) :
      bit C x y = bit B x y := by
    apply Bool.eq_iff_iff.mpr
    rw [bit,bit,decide_eq_true_eq,decide_eq_true_eq]
    exact v _ (mem_product.mpr ⟨m,n⟩)
  rw [g s t,g t u,g s r,g r u,p w x z y i j k l]

theorem Minimal.unique (p : Minimal (cube a n) C) (q : Minimal (cube a n) D)
    (g : Marked C M) (h : Marked D M) (k : (C ∩ D).Nonempty) : C = D := by
  have f : Flat (cube a n) (C ∩ D) := by
    apply Flat.of_local
    intro x
    rcases (C ∩ D ∩ squareBox x 2).eq_empty_or_nonempty with m|m
    · refine ⟨∅,?_,?_⟩
      · intro w x z y _ _ _ _;simp [bit]
      intro e t
      exact iff_of_false (fun r => notMem_empty e (m ▸ mem_inter.mpr ⟨r,t⟩)) (notMem_empty _)
    obtain ⟨σ,b⟩ := p.2.1
    exact ⟨C,b ▸ wall_flat _ σ,fun e t => ⟨fun u => (mem_inter.mp u).1,
      fun u => mem_inter.mpr ⟨u,h.2 (mem_inter.mpr ⟨g.1 u,neighborhood m t⟩)⟩⟩⟩
  obtain ⟨σ,m⟩ := integrate f (inter_subset_left.trans p.sub)
  rw [←m] at k
  exact Subset.antisymm ((p.2.2 σ (m.le.trans inter_subset_left) k).trans
    (m.le.trans inter_subset_right)) ((q.2.2 σ (m.le.trans inter_subset_right) k).trans
      (m.le.trans inter_subset_left))

end Contour
end Magnets
