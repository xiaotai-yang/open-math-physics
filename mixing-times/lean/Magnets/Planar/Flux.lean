import Magnets.Planar.Bonds

/-! # The parity of a dual path has defects precisely at its endpoints -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open Filter Percolation Percolation.Forks
namespace Planar
variable {x y z o a w : Pt} {I Q B T Λ : Region 2} {F G K L : Net} {e : Edge 2}
  {i j : Fin 2} {m n k r s : ℕ} {u v : ℤ} {p b : ℝ}

abbrev Marks := Edge 2 → Bool

def curl (f : Marks) (x : Pt) :=
  (f (hor x) ^^ f (ver (step x 0))) ^^ (f (ver x) ^^ f (hor (step x 1)))

def Flux (x y : Pt) (f : Marks) :=
  ∀ t : Pt, curl f t = (decide (t = x) ^^ decide (t = y))

def join (f g : Marks) : Marks := fun e => f e ^^ g e

def pulse (e : Edge 2) : Marks := fun l => decide (l = cross e)

variable {f g : Marks}
lemma Flux.identity (x : Pt) : Flux x x (fun _ => false) := by
  intro t; simp [curl]

lemma Flux.reverse (h : Flux x y f) : Flux y x f := fun t =>
  (h t).trans (Bool.xor_comm _ _)

lemma exchange (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma curl_join (f g : Marks) (x : Pt) :
    curl (join f g) x = (curl f x ^^ curl g x) := by
  simp only [curl,join]
  rw [exchange (f (hor x)),exchange (f (ver x)),exchange]

lemma Flux.join (h : Flux x y f) (k : Flux y z g) : Flux x z (Planar.join f g) := by
  intro t
  rw [curl_join,h t,k t]
  simp

lemma pulse_flux (h : e ∈ axial Λ) : Flux e.1 e.2 (pulse e) := by
  intro t
  rcases orient h with l|l
  · rw [l]
    change curl (pulse (hor e.1)) t = (decide (t = e.1) ^^ decide (t = step e.1 0))
    simp [curl,pulse]
  rw [l]
  change curl (pulse (ver e.1)) t = (decide (t = e.1) ^^ decide (t = step e.1 1))
  simp [curl,pulse,Bool.xor_comm]

/-- The walk need not be simple. Repeated crossings cancel. -/
theorem wire (p : F ⊆ axial Λ) (h : linked F x y) :
    ∃ f, Flux x y f ∧ ∀ e, f e = true → ∃ k ∈ F, cross k = e := by
  induction h with
  | refl => exact ⟨_,Flux.identity _,by simp⟩
  | @tail a b _ s ih =>
    obtain ⟨f,r,v⟩ := ih
    obtain ⟨k,m,t⟩ : ∃ k ∈ F, Flux a b (pulse k) := by
      rcases s with j|j
      · exact ⟨_,j,pulse_flux (p j)⟩
      exact ⟨_,j,(pulse_flux (p j)).reverse⟩
    refine ⟨_,r.join t,fun e i => ?_⟩
    by_cases y : e = cross k
    · exact ⟨_,m,y.symm⟩
    exact v _ (by simpa [join,pulse,y] using i)

end Planar
end Magnets
