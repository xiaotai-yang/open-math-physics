import Magnets.Planar.Symmetry

/-! # Unoriented adjacency and the canonical orientation of an axial edge -/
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

variable {l : Port} {φ : Pt → Pt}

def Adj (x y : Pt) := (∃ i, y = step x i) ∨ (∃ i, x = step y i)

def unit (x y : ℤ) := y = x+1 ∨ x = y+1

lemma adj_axis (i : Fin 2) :
    Adj x y ↔ (unit (x i) (y i) ∧ x (other i) = y (other i)) ∨
      (unit (x (other i)) (y (other i)) ∧ x i = y i) := by
  have t (j : Fin 2) : j = i ∨ j = other i := by
    fin_cases i <;> fin_cases j <;> decide
  constructor
  · rintro (⟨j,rfl⟩|⟨j,rfl⟩) <;> rcases t j with rfl|rfl <;>
      simp [step,unit,diff,(diff _).symm]
  rintro (⟨h|h,l⟩|⟨h|h,l⟩)
  · exact .inl ⟨i,by rw [site_axis i]; simp [step,h,l,(diff _).symm]⟩
  · exact .inr ⟨i,by rw [site_axis i]; simp [step,h,←l,(diff _).symm]⟩
  · exact .inl ⟨other i,by rw [site_axis i]; simp [step,h,l,diff]⟩
  exact .inr ⟨other i,by rw [site_axis i]; simp [step,h,←l,diff]⟩

lemma turn_adj (o : Pt) (n : ℕ) (c l : Port) (h : Adj x y) :
    Adj (turn o n c l x) (turn o n c l y) := by
  rw [adj_axis c.1] at h
  rw [adj_axis l.1,along,along,across,across]
  unfold unit at *
  unfold mirror
  split_ifs <;> omega

def send (φ : Pt → Pt) (e : Edge 2) : Edge 2 :=
  if ∃ i, φ e.2 = step (φ e.1) i then (φ e.1,φ e.2) else (φ e.2,φ e.1)

lemma left_right (φ : Pt → Pt) (e : Edge 2) :
    send φ e = (φ e.1,φ e.2) ∨ send φ e = (φ e.2,φ e.1) := by
  unfold send;split <;> simp

lemma no_swap (a : e ∈ axial Λ) : e.swap ∉ axial Λ := by
  intro b
  obtain ⟨i,h⟩ := (mem_axial.mp a).2
  obtain ⟨j,k⟩ := (mem_axial.mp b).2
  change e.1 = step e.2 j at k
  have t := congrFun k i
  rw [h,step,step,if_pos rfl] at t
  split at t <;> omega

lemma send_inj (h : Function.Injective φ) (Λ : Region 2) :
    Set.InjOn (send φ) (axial Λ) := by
  intro e a f b r
  have s (k : e.swap = f) : False := no_swap a (k.symm ▸ b)
  rcases left_right φ e with i|i <;> rcases left_right φ f with j|j <;>
    rw [i,j,Prod.mk.injEq,h.eq_iff,h.eq_iff] at r
  · exact Prod.ext r.1 r.2
  · exact (s (Prod.ext r.2 r.1)).elim
  · exact (s (Prod.ext r.1 r.2)).elim
  exact Prod.ext r.2 r.1

end Planar
end Magnets
