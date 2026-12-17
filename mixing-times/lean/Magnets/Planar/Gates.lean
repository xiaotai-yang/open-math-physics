import Magnets.Planar.Trail

/-! # Eight half-sides of a square and paths leaving on each one -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

abbrev Port := Fin 2 × Bool × Bool

def other (i : Fin 2) : Fin 2 := 1-i
@[simp] lemma other_zero : other 0 = 1 := rfl
@[simp] lemma other_one : other 1 = 0 := rfl
@[simp] lemma other_other (i : Fin 2) : other (other i) = i := by fin_cases i <;> rfl
lemma diff (i : Fin 2) : other i ≠ i := by fin_cases i <;> decide

def gate (o : Pt) (n : ℕ) (c : Port) (x y : Pt) :=
  (if c.2.1 then o c.1+n < y c.1 else y c.1 < o c.1) ∧
  (if c.2.2 then (n:ℤ) ≤ 2*(x (other c.1)-o (other c.1))
    else 2*(x (other c.1)-o (other c.1)) ≤ n)

lemma gate_of_exit (e : y ∉ cube o n) (x : Pt) : ∃ c, gate o n c x y := by
  rw [mem_cube] at e
  push Not at e
  obtain ⟨i,t⟩ := e
  let k := 2*(x (other i)-o (other i))
  refine ⟨(i,decide (o i+n < y i),decide ((n:ℤ) ≤ k)),?_⟩
  simp only [gate,decide_eq_true_eq,k]
  split_ifs <;> omega

def Route (Q : Region 2) (F : Net) (x y : Pt) :=
  x ∈ Q ∧ ∃ z ∉ Q, stepIn F x z ∧ linked (away F Q) z y

def Exit (o : Pt) (n : ℕ) (U : Region 2) (c : Port) (F : Net) :=
  ∃ x ∈ cube o n, ∃ z ∉ cube o n, gate o n c x z ∧ stepIn F x z ∧
    ∃ y ∉ U, linked (away F (cube o n)) z y

lemma grows (o : Pt) (n : ℕ) (U : Region 2) (c : Port) : Monotone (Exit o n U c) := by
  rintro F G u ⟨x,i,z,j,k,s,y,h,t⟩
  exact ⟨x,i,z,j,k,s.imp (@u _) (@u _),y,h,linked_mono (filter_subset_filter _ u) t⟩

def escapes (Q U : Region 2) (F : Net) :=
  ∃ x ∈ Q, ∃ y ∉ U, linked F x y

lemma gate_exists (i : cube o n ⊆ I) (a : escapes (cube o n) I F) :
    ∃ c, Exit o n I c F := by
  obtain ⟨x,m,y,j,l⟩ := a
  obtain ⟨w,k,z,h,t,u⟩ := first (linked_symm l) (fun b => j (i b)) m
  obtain ⟨c,p⟩ := gate_of_exit h w
  exact ⟨c,w,k,z,h,p,t,y,j,u⟩

end Planar
end Magnets
