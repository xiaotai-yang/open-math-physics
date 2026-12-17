import Magnets.Planar.Tips

/-! # Locations of the three boundary crossings -/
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

def Portal (o : Pt) (n : ℕ) (Λ : Region 2) (F : Net) (h : Edge 2) :=
  ∃ x y f, y ∉ Λ ∧ Trail o n F x y h f

lemma portal (p : G ⊆ axial B) (h : ClosedBy G F) (w : Exit o n Λ c G) :
    ∃ (x : Pt) (e : Edge 2), Portal o n Λ F (cross e) ∧
      0 ≤ x (other c.1)-o (other c.1) ∧ x (other c.1)-o (other c.1) ≤ (n:ℤ) ∧
      (if c.2.2 then (n:ℤ) ≤ 2*(x (other c.1)-o (other c.1))
        else 2*(x (other c.1)-o (other c.1)) ≤ n) ∧
      (if c.2.1 then x c.1 = o c.1 + n ∧ e = (x,step x c.1)
        else x c.1 = o c.1 ∧ e = (Contour.down x c.1,x)) := by
  obtain ⟨x,i,z,_,u,s,y,j,k⟩ := w
  obtain ⟨e,l,r,t⟩ := from_step p s
  obtain ⟨f,v⟩ := trail p h i l t k
  exact ⟨x,e,⟨x,y,f,j,v⟩,face_coordinates i r t u⟩

lemma upper_port (p : G ⊆ axial B) (h : ClosedBy G F) (w : Exit o n Λ top G) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ (n:ℤ) ≤ 2*i ∧
      Portal o n Λ F (hor (pos o i (n+1))) := by
  obtain ⟨x,e,a,r,t,g,m⟩ := portal p h w
  simp only [top,other_one,if_true] at r t g m
  refine ⟨_,r,t,g,?_⟩
  have j : cross e = hor (pos o (x 0-o 0) (n+1)) := by
    rw [m.2,show (x,step x 1) = ver x from rfl,cross_ver,hor_eq,site_eq]
    simp [step,m.1,add_assoc]
  rwa [j] at a

lemma bottom_port (p : G ⊆ axial B) (h : ClosedBy G F) (w : Exit o n Λ south G) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ Portal o n Λ F (hor (pos o i 0)) := by
  obtain ⟨x,e,a,r,t,_,m⟩ := portal p h w
  simp only [south,other_one,Bool.false_eq_true,if_false] at r t m
  refine ⟨_,r,t,?_⟩
  have j : cross e = hor (pos o (x 0-o 0) 0) := by
    rw [m.2,show (Contour.down x 1,x) = ver (Contour.down x 1) by
      rw [ver,Contour.step_down],cross_ver,Contour.step_down,hor_eq,site_eq]
    simp [m.1]
  rwa [j] at a

lemma side_port (p : G ⊆ axial B) (h : ClosedBy G F) (w : Exit o n Λ leftSide G) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ n ∧ (n:ℤ) ≤ 2*i ∧ Portal o n Λ F (ver (pos o 0 i)) := by
  obtain ⟨x,e,a,r,t,g,m⟩ := portal p h w
  simp only [leftSide,other_zero,Bool.false_eq_true,if_true,if_false] at r t g m
  refine ⟨_,r,t,g,?_⟩
  have j : cross e = ver (pos o 0 (x 1-o 1)) := by
    rw [m.2,show (Contour.down x 0,x) = hor (Contour.down x 0) by
      rw [hor,Contour.step_down],cross_hor,Contour.step_down,ver_eq,site_eq]
    simp [m.1]
  rwa [j] at a

lemma Portal.labels {l : Edge 2} (u : IsCube Λ) (p : F ⊆ axial Λ)
    (h : Portal o n Λ F e) (b : Portal o n Λ F l) :
    ∃ σ, Labels o n Λ F e l σ := by
  obtain ⟨x,y,f,i,s⟩ := h
  obtain ⟨w,z,g,j,t⟩ := b
  exact Planar.labels u p s t i j

end Planar
end Magnets
