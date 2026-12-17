import Magnets.Planar.Pad

/-! # A symmetry carrying any chosen half-side to any other -/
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

def mirror (n : ℕ) (a b : Bool) (u : ℤ) := if a = b then u else (n:ℤ)-u

def turn (o : Pt) (n : ℕ) (c l : Port) (x : Pt) : Pt := fun j =>
  o j + if j = l.1 then mirror n c.2.1 l.2.1 (x c.1-o c.1)
    else mirror n c.2.2 l.2.2 (x (other c.1)-o (other c.1))

lemma along (o : Pt) (n : ℕ) (c l : Port) (x : Pt) :
    turn o n c l x l.1 = o l.1 + mirror n c.2.1 l.2.1 (x c.1-o c.1) :=
  by rw [turn,if_pos rfl]

lemma across (o : Pt) (n : ℕ) (c l : Port) (x : Pt) :
    turn o n c l x (other l.1) = o (other l.1) +
      mirror n c.2.2 l.2.2 (x (other c.1)-o (other c.1)) := by rw [turn,if_neg (diff _)]

lemma site_axis (i : Fin 2) : x = y ↔ x i = y i ∧ x (other i) = y (other i) := by
  fin_cases i <;> simp [site_eq,and_comm]

lemma turn_inj (o : Pt) (n : ℕ) (c l : Port) : Function.Injective (turn o n c l) := by
  intro x y h
  rw [site_axis l.1,along,along,across,across] at h
  rw [site_axis c.1]
  unfold mirror at h
  split_ifs at h <;> omega

lemma pad_axis (i : Fin 2) :
    x ∈ pad o n r ↔ (- (r:ℤ) ≤ x i-o i ∧ x i-o i ≤ (n:ℤ)+r) ∧
    (-(r:ℤ) ≤ x (other i)-o (other i) ∧ x (other i)-o (other i) ≤ (n:ℤ)+r) := by
  rw [mem_pad]
  have t (j : Fin 2) : j = i ∨ j = other i := by
    fin_cases i <;> fin_cases j <;> decide
  constructor
  · intro h
    have := h i; have := h (other i)
    omega
  intro h j
  rcases t j with rfl|rfl <;> omega

lemma turn_pad : turn o n c l x ∈ pad o n r ↔ x ∈ pad o n r := by
  rw [pad_axis l.1,pad_axis c.1,along,across]
  unfold mirror
  split_ifs <;> omega

lemma turn_cube : turn o n c l x ∈ cube o n ↔ x ∈ cube o n := by
  simpa only [pad,Nat.mul_zero,Nat.add_zero,Nat.cast_zero,sub_zero] using
    (turn_pad (o:=o) (n:=n) (c:=c) (l:=l) (x:=x) (r:=0))

lemma turn_gate (h : gate o n c x y) (l : Port) :
    gate o n l (turn o n c l x) (turn o n c l y) := by
  have a (b k : Bool) (u : ℤ)
      (y : if b then (n:ℤ) < u else u < 0) :
      if k then (n:ℤ) < mirror n b k u else mirror n b k u < 0 := by
    cases b <;> cases k <;> simp [mirror] at y ⊢ <;> omega
  have t (b k : Bool) (u : ℤ) (y : if b then (n:ℤ) ≤ 2*u else 2*u ≤ n) :
      if k then (n:ℤ) ≤ 2*mirror n b k u else 2*mirror n b k u ≤ n := by
    cases b <;> cases k <;> simp [mirror] at y ⊢ <;> omega
  rw [gate,along,across,add_sub_cancel_left]
  refine ⟨?_,t _ _ _ h.2⟩
  have f := h.1
  have b := a c.2.1 l.2.1 (y c.1-o c.1) (by split_ifs at f ⊢ <;> omega)
  split_ifs at b ⊢ <;> omega

end Planar
end Magnets
