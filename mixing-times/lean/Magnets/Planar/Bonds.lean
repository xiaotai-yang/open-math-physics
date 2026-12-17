import Magnets.Contour.Potential
import Magnets.Forks.Open
import Magnets.Coins.Fair

/-!
# Coordinates and the edge duality on the square lattice
A dual site denotes the lower left corner of a unit square.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
abbrev Pt := Site 2
abbrev Net := Finset (Edge 2)
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

def atXY (u v : ℤ) : Pt := ![u,v]

@[simp] lemma first_coord (u v : ℤ) : atXY u v 0 = u := rfl
@[simp] lemma last_coord (u v : ℤ) : atXY u v 1 = v := rfl

lemma site_eq : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 :=
  ⟨fun h => h ▸ ⟨rfl,rfl⟩,fun h => by funext i;fin_cases i; exact h.1; exact h.2⟩

lemma xy_cube : x ∈ cube o n ↔
    o 0 ≤ x 0 ∧ x 0 ≤ o 0+n ∧ o 1 ≤ x 1 ∧ x 1 ≤ o 1+n :=
  ⟨fun h => ⟨(mem_cube.mp h 0).1,(mem_cube.mp h 0).2,mem_cube.mp h 1⟩,
    fun h => mem_cube.mpr fun i => by fin_cases i; exact ⟨h.1,h.2.1⟩;exact h.2.2⟩

def hor (x : Pt) : Edge 2 := (x,step x 0)
def ver (x : Pt) : Edge 2 := (x,step x 1)

@[simp] lemma hor_eq : hor x = hor y ↔ x = y :=
  ⟨fun h => congrArg Prod.fst h,fun h => congrArg hor h⟩
@[simp] lemma ver_eq : ver x = ver y ↔ x = y :=
  ⟨fun h => congrArg Prod.fst h,fun h => congrArg ver h⟩
@[simp] lemma ver_ne_hor (x y : Pt) : ver x ≠ hor y := by
  intro h
  have a : x = y := congrArg Prod.fst h
  have b : step x 1 = step y 0 := congrArg Prod.snd h
  simp [a] at b
  have c := congrFun b 0
  simp [step] at c
@[simp] lemma hor_ne_ver (x y : Pt) : hor x ≠ ver y := (ver_ne_hor y x).symm

@[simp] lemma same_step : step x i = step y i ↔ x = y :=
  ⟨fun h => by rw [←Contour.down_step x i,h,Contour.down_step],fun h => h ▸ rfl⟩

def cross (e : Edge 2) : Edge 2 :=
  if e.1 0 = e.2 0 then hor e.2 else ver e.2

@[simp] lemma cross_hor (x : Pt) : cross (hor x) = ver (step x 0) := by simp [cross,hor,step]
@[simp] lemma cross_ver (x : Pt) : cross (ver x) = hor (step x 1) := by simp [cross,ver,step]

lemma orient (a : e ∈ axial Λ) : e = hor e.1 ∨ e = ver e.1 := by
  obtain ⟨i,h⟩ := (mem_axial.mp a).2
  fin_cases i
  · exact Or.inl (Prod.ext rfl h)
  exact Or.inr (Prod.ext rfl h)

lemma cross_inj (Λ : Region 2) : Set.InjOn cross (axial Λ) := by
  intro e i f j h
  rcases orient i with k|k <;> rcases orient j with l|l <;>
    rw [k,l] at h ⊢ <;> simp only [cross_hor,cross_ver,hor_eq,ver_eq,ver_ne_hor,
      hor_ne_ver,same_step] at h ⊢ <;> exact h

end Planar
end Magnets
