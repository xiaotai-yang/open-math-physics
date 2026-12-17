import Magnets.Planar.Flux

/-! # Integrate a dual crossing parity when both endpoints lie outside the box -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

variable {f : Marks}

lemma around (l : curl f w = false)
    (p : (w,x) ∈ axial Λ) (q : (w,z) ∈ axial Λ)
    (r : (x,y) ∈ axial Λ) (s : (z,y) ∈ axial Λ) :
    (f (w,x) ^^ f (x,y)) = (f (w,z) ^^ f (z,y)) := by
  by_cases e : x = z
  · rw [e]
  have h : (f (hor w) ^^ f (ver (step w 0))) = (f (ver w) ^^ f (hor (step w 1))) := by
    rw [curl] at l
    exact (show ∀ a b : Bool, (a ^^ b) = false → a = b by
      intro a b;cases a <;> cases b <;> decide) _ _ l
  obtain ⟨i,a⟩ := (mem_axial.mp p).2
  obtain ⟨j,b⟩ := (mem_axial.mp q).2
  obtain ⟨k,c⟩ := (mem_axial.mp r).2
  obtain ⟨u,d⟩ := (mem_axial.mp s).2
  change x = step w i at a
  change z = step w j at b
  change y = step x k at c
  change y = step z u at d
  subst x;subst z
  have v := congrFun (c.symm.trans d) 0
  have g : (i=0 ∧ j=1 ∧ k=1 ∧ u=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ u=1) := by
    have n : i ≠ j := fun y => e (y ▸ rfl)
    simp only [step] at v
    split_ifs at v <;> omega
  rw [show f (step w i,y) = f (step w i,step (step w i) k) by rw [←c],
      show f (step w j,y) = f (step w j,step (step w j) u) by rw [←d]]
  rcases g with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact h
  exact h.symm

def Colors (Λ : Region 2) (σ : Pt → Bool) (f : Marks) :=
  ∀ e ∈ axial Λ, (σ e.1 ^^ σ e.2) = f e

theorem color (h : IsCube Λ) (p : x ∉ Λ) (q : y ∉ Λ) (j : Flux x y f) :
    ∃ σ, Colors Λ σ f := by
  obtain ⟨a,n,rfl⟩ := h
  let I := cube a n
  let C := (axial I).filter (fun e => f e)
  have k {u v} (h : (u,v) ∈ axial I) : Contour.bit C u v = f (u,v) := by
    simp [Contour.bit,C,h]
  have z : Contour.Flat I C := by
    intro w u v l i m r s
    rw [k i,k m,k r,k s]
    have e := (mem_axial.mp i).1.1
    have g : w ≠ x := fun h => p (h ▸ e)
    have t : w ≠ y := fun h => q (h ▸ e)
    exact around (by simp [j w,g,t]) i m r s
  obtain ⟨σ,b⟩ := Contour.integrate z (filter_subset _ _)
  refine ⟨σ,?_⟩
  rintro ⟨x,y⟩ t
  exact (Contour.bit_of_walls t σ).symm.trans (by rw [b,k t])

end Planar
end Magnets
