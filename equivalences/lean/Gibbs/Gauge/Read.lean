import Gibbs.Forms.Projection
import Gibbs.Gluing.Peel

/-! # Edge spins and the plaquette check map -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Parity Gibbs.Gluing
open scoped Classical symmDiff
namespace Gibbs.Gauge
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n a r : ℕ} {W V : Box d} {I : Finset (Fin d)} {i j : Fin d}
  {f g : Forms.Field d} {x y z : Site d} {Λ A B C X Y : Region d} {s t : Bits Λ}

def val (b : Bool) : 𝔹 := if b then 1 else 0
def bit (v : 𝔹) : Bool := decide (v ≠ 0)
lemma bit_val (b : Bool) : bit (val b) = b := by cases b <;> simp [bit,val]
lemma val_bit (v : 𝔹) : val (bit v) = v := by revert v;decide
lemma val_add (b c : Bool) : val (b ^^ c) = val b + val c := by cases b <;> cases c <;> decide

def spins (s : Bits Λ) : Forms.Field d := fun x => if h : x ∈ Λ then val (s ⟨x,h⟩) else 0
def isEdge (W : Box d) (I : Finset (Fin d)) (x : Site d) :=
  Active W x ∧ degree I x = 1
def input (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) :=
  limit (isEdge W I) (spins s)
def flux (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) :=
  Forms.diff W I (input W I s)

lemma spin_at (s : Bits Λ) (h : x ∈ Λ) : spins s x = val (s ⟨x,h⟩) := dif_pos h
lemma input_typed (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) :
    Typed W I 1 (input W I s) := fun _ j => (lim_use j).1
lemma flux_typed (W : Box d) (I : Finset (Fin d)) (s : Bits Λ) :
    Typed W I 2 (flux W I s) := (input_typed W I s).diff
lemma input_add (W : Box d) (I : Finset (Fin d)) (s t : Bits Λ) :
    input W I (s ⊻ t) = input W I s + input W I t := by
  funext x
  simp only [input,limit,spins,Pi.add_apply,at_add,val_add]
  split_ifs <;> simp

lemma flux_add (W : Box d) (I : Finset (Fin d)) (s t : Bits Λ) :
    flux W I (s ⊻ t) = flux W I s + flux W I t := by
  rw [flux,input_add,Forms.diff_add];rfl

lemma toggle (u v : 𝔹) : u + v ≠ 0 ↔ (u ≠ 0 ∧ ¬v ≠ 0) ∨ (v ≠ 0 ∧ ¬u ≠ 0) := by
  revert u v;decide

def code (W : Box d) (I : Finset (Fin d)) (Λ : Region d) : Code Λ where
  cells := Λ
  inside := Subset.refl _
  read s := Λ.filter fun x => flux W I s x ≠ 0
  sub _ := filter_subset _ _
  plus s t := by
    ext x
    by_cases h : x ∈ Λ <;> simp [h,flux_add,mem_symmDiff,toggle]


end Gibbs.Gauge
