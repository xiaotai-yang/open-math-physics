import Gibbs.Peierls.Neighbors
import Mathlib.Data.Finset.Max

/-!
# Minimal separating cuts

A marker set may contain many separated cuts. A fixed marked bond belongs
to at most one minimal cut whose entire neighborhood obeys the marking.
This is the counting step that replaces contour enumeration.
-/
namespace Gibbs.Peierls
open Finset
variable {n : ℕ} {i : Index n} {C D M : Finset (Bond n)}

def Critical (i : Index n) (C : Finset (Bond n)) : Prop :=
  (∃ σ, Separates i σ ∧ walls σ = C) ∧
  ∀ τ, Separates i τ → walls τ ⊆ C → C ⊆ walls τ

theorem critical_subset {σ : Spins n} (h : Separates i σ) :
    ∃ C, Critical i C ∧ C ⊆ walls σ := by
  classical
  let A := univ.filter fun τ : Spins n => Separates i τ ∧ walls τ ⊆ walls σ
  have a : σ ∈ A := mem_filter.mpr ⟨mem_univ _,h,Subset.refl _⟩
  obtain ⟨τ,b,k⟩ := exists_min_image A (fun u => (walls u).card) ⟨σ,a⟩
  obtain ⟨_,p,u⟩ := mem_filter.mp b
  refine ⟨walls τ,⟨⟨τ,p,rfl⟩,?_⟩,u⟩
  intro η q w
  by_contra t
  exact (card_lt_card (show walls η ⊂ walls τ from ⟨w,t⟩)).not_ge
    (k η (mem_filter.mpr ⟨mem_univ _,q,w.trans u⟩))

def Marked (C M : Finset (Bond n)) := C ⊆ M ∧ M ∩ neighborhood C ⊆ C

lemma Marked.inter_square (h : Marked C M) (k : Marked D M)
    {x y : Index n} (a : Square C x y) : Square (C ∩ D) x y := by
  by_cases w : ∃ e ∈ plaquette x y, e ∈ C ∩ D
  · obtain ⟨e,he,g⟩ := w
    refine a.of_agree ?_
    intro f hf
    apply Bool.eq_iff_iff.mpr
    rw [bit_true,bit_true]
    exact ⟨fun m => (mem_inter.mp m).1,fun m =>
      mem_inter.mpr ⟨m,k.2 (mem_inter.mpr
        ⟨h.1 m,neighbor_mem (mem_inter.mp g).2 (adjacent he hf)⟩)⟩⟩
  · have z : Square (∅ : Finset (Bond n)) x y := by simp [Square,bit]
    apply z.of_agree
    intro f hf
    have a' : f ∉ C ∩ D := fun t => w ⟨f,hf,t⟩
    simp [bit,a']

theorem Critical.unique (p : Critical i C) (q : Critical i D)
    (h : Marked C M) (k : Marked D M) (u : (C ∩ D).Nonempty) : C = D := by
  obtain ⟨σ,s,rfl⟩ := p.1
  have a : walls (potential (walls σ ∩ D)) = walls σ ∩ D :=
    integrate inter_subset_left (fun x y => h.inter_square k (wall_square σ x y))
  let τ := potential (walls σ ∩ D)
  have b : walls τ ⊆ walls σ := a.le.trans inter_subset_left
  have c : walls τ ⊆ D := a.le.trans inter_subset_right
  by_cases t : Separates i τ
  · exact Subset.antisymm ((p.2 τ t b).trans c) ((q.2 τ t c).trans b)
  · have r : walls σ ⊆ walls σ \ walls τ := by
      have l := p.2 (toggle σ τ) (s.toggle t)
      rw [walls_toggle b] at l
      exact l sdiff_subset
    obtain ⟨e,he⟩ := u
    exact False.elim ((mem_sdiff.mp (r (mem_inter.mp he).1)).2 (a.ge he))

end Gibbs.Peierls
