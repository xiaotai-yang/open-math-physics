import Gibbs.Contour.Grid

/-! # Clipping at physical boundaries preserves the needed buffers -/
noncomputable section
open Finset Real
namespace Gibbs.Contour
open Blocks Exchange

variable {u α n r R s w k : ℕ} {z x y : ℤ} {Λ I X G T : Region 2} {a : Fin 2}
  {L D : Interaction 2} {m : Finset ℤ} {p q : Site 2}

def outline (Λ I : Region 2) (u : ℕ) (z : ℤ) (r : ℕ) :=
  hood Λ ((centers I u z).image (point u z)) r

lemma mem_outline :
    p ∈ outline Λ I u z r ↔ p ∈ Λ ∧ ∃ i ∈ I, Near r (point u z (addr u z i)) p := by
  simp only [outline,centers,mem_hood,mem_image]
  exact ⟨fun ⟨a,_,⟨_,⟨i,t,rfl⟩,rfl⟩,q⟩ => ⟨a,i,t,q⟩,
    fun ⟨a,i,t,q⟩ => ⟨a,_,⟨_,⟨i,t,rfl⟩,rfl⟩,q⟩⟩

lemma inside (a : I ⊆ Λ) (h : 0 < u) (v : 100*u ≤ r) : I ⊆ outline Λ I u z r :=
  fun x b => mem_outline.mpr ⟨a b,x,b,(index_close h _).mono v⟩

lemma surrounded (h : 0 < u) (t : 100*u + r ≤ n) :
    outline Λ I u z r ⊆ hood Λ I n := by
  intro x l
  obtain ⟨a,i,b,e⟩ := mem_outline.mp l
  exact mem_hood.mpr ⟨a,i,b,((index_close h _).symm.trans e).mono t⟩

lemma interpolate {b : Site 2} (a : IsCube Λ) (l : p ∈ Λ) (v : b ∈ Λ) (j : Near r q b)
    (e : Near (r+s) q p) : ∃ x ∈ Λ, Near r q x ∧ Near s x p := by
  obtain ⟨t,w,rfl⟩ := a
  let x : Site 2 := fun i => max (q i - r) (min (q i + r) (p i))
  refine ⟨x,mem_cube.mpr ?_,?_,?_⟩
  · intro i
    have := mem_cube.mp l i
    have := mem_cube.mp v i
    have := j i
    unfold x
    omega
  · intro i
    unfold x
    omega
  intro i
  have := e i
  unfold x
  omega

lemma clip (a : IsCube Λ) (v : I ⊆ Λ) (h : 0 < u) (l : 100*u ≤ r) (t : n ≤ r+s) :
    outline Λ I u z n ⊆ hood Λ (outline Λ I u z r) s := by
  intro x c
  obtain ⟨p,i,b,y⟩ := mem_outline.mp c
  obtain ⟨j,q,g,f⟩ := interpolate a p (v b) ((index_close h i).mono l) (y.mono t)
  exact mem_hood.mpr ⟨p,j,mem_outline.mpr ⟨q,i,b,g⟩,f⟩

end Gibbs.Contour
