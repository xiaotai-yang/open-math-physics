import Gibbs.Contour.Marks

/-! # A crossing term can be attached to a supporting line -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

lemma project {b : Site 2} (l : Near r b p) (v : ¬ Near r b q)
    (d : Small X R) (e : p ∈ X) (f : q ∈ X) :
    ∃ (a : Fin 2) (t : Site 2), (∀ y ∈ X, Near R t y) ∧
      (t a = b a - r ∨ t a = b a + r) := by
  obtain ⟨i,g⟩ := not_forall.mp v
  have h := l i
  let x : ℤ := if q i < b i - r then b i - r else b i + r
  refine ⟨i,fun j => if j = i then x else p j,?_,by simp only [if_true]; unfold x; split <;> simp⟩
  intro y u j
  by_cases t : j = i
  · subst j
    simp only [if_true]
    have := d _ e _ u i
    have := d _ f _ u i
    unfold x
    split <;> omega
  simp only [if_neg t]
  exact d _ e _ u j

def Located (I X : Region 2) (u : ℕ) (z : ℤ) (r R : ℕ) (a : Fin 2) (p : Site 2) :=
  (∀ y ∈ X, Near R p y) ∧ p a ∈ marks I u z r ∧ Line z u r (p a)

lemma locate (h : RangeOn Λ L R) (e : X ∈ seam Λ L (outline Λ I u z r)) :
    ∃ a p, Located I X u z r R a p := by
  obtain ⟨b,w,l,v⟩ := mem_seam.mp e
  obtain ⟨p,f,t⟩ := not_disjoint_iff.mp v
  obtain ⟨q,g,m⟩ := not_subset.mp l
  obtain ⟨_,x,a,k⟩ := mem_outline.mp t
  have n : ¬ Near r (point u z (addr u z x)) q :=
    fun j => m (mem_outline.mpr ⟨(mem_supports.mp b).2 g,x,a,j⟩)
  obtain ⟨i,y,j,d⟩ := project k n (h X b w) f g
  exact ⟨i,y,j,mark a d⟩

end Gibbs.Contour
