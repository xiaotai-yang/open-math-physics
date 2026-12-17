import Magnets.Planar.Gates

/-! # Three primal ports and the interlaced dual ports -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

variable {c : Port} {σ : Pt → Bool} {f : Marks}

def east : Port := (0,true,false)
def north : Port := (1,true,false)
def west : Port := (0,false,false)
def south : Port := (1,false,false)
def top : Port := (1,true,true)
def leftSide : Port := (0,false,true)

lemma face_coordinates (b : x ∈ cube o n) (j : e ∈ axial Λ)
    (s : e = (x,z) ∨ e = (z,x)) (g : gate o n c x z) :
    let v := x (other c.1) - o (other c.1)
    0 ≤ v ∧ v ≤ n ∧
    (if c.2.2 then (n:ℤ) ≤ 2*v else 2*v ≤ n) ∧
    (if c.2.1 then x c.1 = o c.1 + n ∧ e = (x,step x c.1)
     else x c.1 = o c.1 ∧ e = (Contour.down x c.1,x)) := by
  refine ⟨by have := mem_cube.mp b (other c.1); omega,
    by have := mem_cube.mp b (other c.1); omega,g.2,?_⟩
  have v := mem_cube.mp b c.1
  have y := g.1
  obtain ⟨i,h⟩ := (mem_axial.mp j).2
  rcases s with rfl|rfl
  · change z = step x i at h
    rw [h,step] at y
    split_ifs at y ⊢ <;> first | omega | skip
    rename_i r u
    exact ⟨by omega,by rw [h,u]⟩
  change x = step z i at h
  have k := congrFun h c.1
  rw [step] at k
  split_ifs at k y ⊢ <;> first | omega | skip
  have u : i = c.1 := by omega
  exact ⟨by omega,by rw [h,←u,Contour.down_step]⟩

lemma from_step (p : F ⊆ axial Λ) (h : stepIn F x z) :
    ∃ e ∈ F, e ∈ axial Λ ∧ (e = (x,z) ∨ e = (z,x)) := by
  rcases h with g|g
  · exact ⟨_,g,p g,.inl rfl⟩
  exact ⟨_,g,p g,.inr rfl⟩

lemma tip (p : F ⊆ axial Λ) (a : Exit o n I c F) :
    ∃ x y, y ∉ I ∧ Route (cube o n) F x y ∧
      0 ≤ x (other c.1)-o (other c.1) ∧ x (other c.1)-o (other c.1) ≤ (n:ℤ) ∧
      (if c.2.2 then (n:ℤ) ≤ 2*(x (other c.1)-o (other c.1))
        else 2*(x (other c.1)-o (other c.1)) ≤ n) ∧
      x c.1 = o c.1 + if c.2.1 then (n:ℤ) else 0 := by
  obtain ⟨x,h,z,k,g,s,y,i,l⟩ := a
  obtain ⟨e,_,m,w⟩ := from_step p s
  obtain ⟨b,d,u,v⟩ := face_coordinates h m w g
  refine ⟨x,y,i,⟨h,z,k,s,l⟩,b,d,u,?_⟩
  split_ifs at v ⊢ <;> simp [v.1]

end Planar
end Magnets
