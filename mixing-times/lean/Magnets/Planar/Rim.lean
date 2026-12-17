import Magnets.Planar.Color

/-! # Which bonds can be crossed by a walk of adjacent faces -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

def pos (o : Pt) (u v : ℤ) : Pt := atXY (o 0+u) (o 1+v)
@[simp] lemma pos₀ (o : Pt) (u v : ℤ) : pos o u v 0 = o 0+u := rfl
@[simp] lemma pos₁ (o : Pt) (u v : ℤ) : pos o u v 1 = o 1+v := rfl
@[simp] lemma pos_eq {u' v' : ℤ} : pos o u v = pos o u' v' ↔ u = u' ∧ v = v' := by
  rw [site_eq];simp

lemma right (o : Pt) (u v : ℤ) : step (pos o u v) 0 = pos o (u+1) v := by
  rw [site_eq];simp [step,add_assoc]
lemma up (o : Pt) (u v : ℤ) : step (pos o u v) 1 = pos o u (v+1) := by
  rw [site_eq];simp [step,add_assoc]

def Rim (o : Pt) (n : ℕ) (e : Edge 2) :=
  e.1 ∈ cube o n ∧ e.2 ∈ cube o n ∧
    ((e.1 0 = e.2 0 ∧ (e.1 0 = o 0 ∨ e.1 0 = o 0+n)) ∨
     (e.1 1 = e.2 1 ∧ (e.1 1 = o 1 ∨ e.1 1 = o 1+n)))

lemma inner (h : e ∈ axial (cube o n)) :
    ends (cross e) ⊆ cube o (n+1) ∧ ¬ Rim o (n+1) (cross e) := by
  have k := (mem_axial.mp h).1
  rcases orient h with l|l <;> rw [l] at k ⊢ <;>
    simp only [cross_hor,cross_ver] <;>
    rw [ends,insert_subset_iff,singleton_subset_iff] <;>
    simp [Rim,xy_cube,hor,ver,step] at k ⊢ <;> omega

lemma outer (i : e ∈ axial Λ) (h : e.1 ∉ cube o n) (k : e.2 ∉ cube o n) :
    ¬ Rim o (n+1) (cross e) := by
  rcases orient i with l|l <;> rw [l] at h k ⊢ <;> simp only [cross_hor,cross_ver] <;>
    simp [Rim,xy_cube,hor,ver,step] at h k ⊢ <;> omega

end Planar
end Magnets
