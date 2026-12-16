import Gibbs.Contour.Interval

/-! # Excluding the test, exterior and changed strip -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

def Along (Λ : Region 2) (L D : Interaction 2) (a : Fin 2) (z : ℤ) (R : ℕ) :=
  ∀ X ∈ supports Λ, L X ≠ D X → ∀ p ∈ X, close R (p a) z

def clean (Λ T : Region 2) (a : Fin 2) (z : ℤ) (R w : ℕ) : Region 2 := by
  classical
  exact ((hood Λ T (100*w)) \ T).filter fun p => ¬ close R (p a) z

lemma mem_clean :
    p ∈ clean Λ T a z R w ↔ (p ∈ hood Λ T (100*w) ∧ p ∉ T) ∧ ¬ close R (p a) z := by
  classical
  simp only [clean,mem_filter,mem_sdiff]

lemma canonical (h : Along Λ L D a z R) (T : Region 2) (w : ℕ) :
    clean Λ T a z R w ⊆ hood Λ T (100*w) ∧ Disjoint T (clean Λ T a z R w) ∧
    Identical Λ (clean Λ T a z R w) L D :=
  ⟨fun _ t => (mem_clean.mp t).1.1,
   disjoint_left.mpr fun _ b t => (mem_clean.mp t).1.2 b,
   fun X b d => disjoint_left.mpr fun p e t => (mem_clean.mp t).2 (h X b d p e)⟩

lemma buffer {W : Region 2}
    (h : RangeOn Λ L R) (e : X ∈ seam Λ L W)
    (j : hood Λ T (50*w) ⊆ W) (l : W ⊆ hood Λ T (50*w))
    (t : R ≤ s) (v : s ≤ w) (b : p ∈ hood Λ X (15*s)) :
    p ∈ hood Λ T (100*w) ∧ p ∉ T := by
  obtain ⟨m,c,f,g⟩ := mem_seam.mp e
  obtain ⟨r,y,u,n⟩ := mem_hood.mp b
  obtain ⟨x,k,d⟩ := not_disjoint_iff.mp g
  obtain ⟨z,q,i⟩ := not_subset.mp f
  refine ⟨double_hood (b:=R+15*s) (a:=50*w) (by omega)
    (mem_hood.mpr ⟨r,x,l d,(h X m c _ k _ u).trans n⟩),?_⟩
  intro o
  exact i (j (mem_hood.mpr ⟨(mem_supports.mp m).2 q,p,o,
    (n.symm.trans (h X m c _ u _ q)).mono (by omega)⟩))

end Gibbs.Contour
