import Magnets.Chart.Map

/-! # Translating the tile across a square with a one-site buffer -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets

namespace Chiral
namespace Tile
namespace Chart

open AxisOrder Tiny
variable {n k N : ℕ} {t u a x y : Site 2} {p q : Offset} {s s' : Slot} {b b' : Bool}
  {Λ : Region 2}

def vec (x y : ℤ) : Site 2 := fun i => if i=0 then x else y
@[simp] lemma v0 (x y : ℤ) : vec x y 0 = x := rfl
@[simp] lemma v1 (x y : ℤ) : vec x y 1 = y := rfl

lemma same (h : x 0 = y 0) (v : x 1 = y 1) : x=y := by
  funext j;fin_cases j
  · exact h
  exact v

def tiles (n : ℕ) := box 2 (10*n + 19)
def pixel (a t : Site 2) (p : Offset) :=
  vec (a 0 + 1 + 8*t 0 + p.1) (a 1 + 1 + 8*t 1 + p.2)

lemma tile_range (i : t ∈ tiles n) (j : Fin 2) : 0 ≤ t j ∧ t j ≤ 10*(n:ℤ)+19 := by
  simpa [tiles,box] using mem_cube.mp i j

lemma insulated (k₀ : 200*(n+1) ≤ k) (i : t ∈ tiles n)
    (h : valid p) (v : Near 1 (pixel a t p) y) : y ∈ cube a k := by
  obtain ⟨g,l⟩ := h
  refine mem_cube.mpr fun j => ?_
  have w := tile_range i j
  have e := v j
  fin_cases j <;> simp [pixel] at * <;> omega

def Fits (Λ : Region 2) (a : Site 2) (n : ℕ) :=
  ∀ t ∈ tiles n, ∀ p, valid p → pixel a t p ∈ Λ

lemma fits (k₀ : 200*(n+1) ≤ k) (h : cube a k ⊆ Λ) : Fits Λ a n :=
  fun _ i _ q => h (insulated k₀ i q (near_self _ _))

lemma inj (h : valid p) (v : valid q) (e : pixel a t p = pixel a u q) : t=u ∧ p=q := by
  have e₀ := congrFun e 0
  have e₁ := congrFun e 1
  obtain ⟨_,_⟩ := h
  obtain ⟨_,_⟩ := v
  simp only [pixel,v0,v1] at e₀ e₁
  exact ⟨same (by omega) (by omega),Prod.ext (by omega) (by omega)⟩

lemma axial_pixel (t a : Site 2) (v : touch p q) :
    (∃ i, pixel a t q = step (pixel a t p) i) ∨ ∃ i, pixel a t p = step (pixel a t q) i := by
  rcases v with ⟨h|h,s⟩ | ⟨h|h,s⟩
  · left;refine ⟨0,same ?_ ?_⟩ <;> simp [pixel,step] <;> omega
  · right;refine ⟨0,same ?_ ?_⟩ <;> simp [pixel,step] <;> omega
  · left;refine ⟨1,same ?_ ?_⟩ <;> simp [pixel,step] <;> omega
  right;refine ⟨1,same ?_ ?_⟩ <;> simp [pixel,step] <;> omega

end Chart
end Tile
end Chiral
end Magnets
