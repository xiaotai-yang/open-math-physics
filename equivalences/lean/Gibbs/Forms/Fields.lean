import Gibbs.Interval.Primitive

/-! # Coordinate derivatives and degree on a doubled cubical lattice -/
noncomputable section
open Finset Function Gibbs.Interval
open scoped Classical
namespace Gibbs.Forms
local notation "𝔹" => LineValue
variable {d : ℕ}

abbrev Box (d : ℕ) := Fin d → Line
abbrev Field (d : ℕ) := Site d → 𝔹

def Active (W : Box d) (x : Site d) := ∀ i, (W i).active (x i)
def degree (I : Finset (Fin d)) (x : Site d) := (I.filter (fun i => x i % 2 = 1)).card
def Typed (W : Box d) (I : Finset (Fin d)) (r : ℕ) (f : Field d) :=
  ∀ x, f x ≠ 0 → Active W x ∧ degree I x = r

def row (i : Fin d) (f : Field d) (x : Site d) : ℤ → 𝔹 := fun t => f (update x i t)
def dir (W : Box d) (i : Fin d) (f : Field d) : Field d :=
  fun x => (W i).diff (row i f x) (x i)
def lift (W : Box d) (i : Fin d) (m : Rule) (f : Field d) : Field d :=
  fun x => m.lift (W i) (row i f x) (x i)
def diff (W : Box d) (I : Finset (Fin d)) (f : Field d) := ∑ i ∈ I, dir W i f

variable {W : Box d} {I : Finset (Fin d)} {i : Fin d} {x : Site d} {r : ℕ} {t : ℤ}

lemma Active.update (a : Active W x) (v : (W i).active t) : Active W (Function.update x i t) := by
  intro j
  by_cases h : j = i
  · subst j; simpa using v
  · rw [update_of_ne h];exact a _

lemma from_update (a : Active W (update x i t)) (v : (W i).active (x i)) : Active W x := by
  simpa using a.update v

lemma degree_at (a : i ∈ I) (x : Site d) :
    degree I x = degree (I.erase i) x + if x i % 2 = 1 then 1 else 0 := by
  rw [degree,degree]
  conv => lhs;rw [← insert_erase a,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma degree_update (a : i ∈ I) (x : Site d) (t : ℤ) :
    degree I (update x i t) = degree (I.erase i) x + if t%2 = 1 then 1 else 0 := by
  rw [degree_at a,update_self]
  congr 1
  unfold degree
  congr 1
  exact filter_congr fun _ h => by rw [update_of_ne (mem_erase.mp h).1]

lemma Typed.zero (W : Box d) (I : Finset (Fin d)) (r : ℕ) : Typed W I r 0 :=
  fun _ u => absurd rfl u

lemma Typed.add {f g : Field d} (p : Typed W I r f) (q : Typed W I r g) : Typed W I r (f+g) := by
  intro x h
  by_cases i : f x = 0
  · exact q x (fun w => h (by rw [Pi.add_apply,i,w,add_zero]))
  exact p x i


end Gibbs.Forms
