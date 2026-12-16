import Gibbs.Gluing.Repair
import Mathlib.Data.ZMod.Basic

/-! # Doubled coordinates for vertex and edge fields in characteristic two -/
noncomputable section
open Finset
open scoped Classical
namespace Gibbs.Interval

abbrev LineValue := ZMod 2
local notation "𝔹" => LineValue

@[simp] lemma cancel (u : 𝔹) : u + u = 0 := by
  simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel u
@[simp] lemma cancel_left (u v : 𝔹) : u + (u + v) = v := by
  rw [← add_assoc,cancel,zero_add]

structure Line where
  lo : ℤ
  hi : ℤ
  ban : ℤ → Prop

def Line.allows (I : Line) (x : ℤ) := I.lo ≤ x ∧ x ≤ I.hi
def Line.vertex (I : Line) (x : ℤ) := x % 2 = 0 ∧ I.allows x
def Line.free (I : Line) (x : ℤ) := I.vertex x ∧ ¬I.ban x
def Line.edge (I : Line) (x : ℤ) := x % 2 = 1 ∧ I.lo < x ∧ x < I.hi
def Line.active (I : Line) (x : ℤ) := I.free x ∨ I.edge x
def Line.diff (I : Line) (f : ℤ → 𝔹) (x : ℤ) :=
  if I.edge x then f (x-1) + f (x+1) else 0

variable {I : Line} {x y b : ℤ} {f g : ℤ → 𝔹}

lemma Line.active.allows (a : I.active x) : I.allows x := by
  rcases a with a|a
  · exact a.1.2
  · exact ⟨a.2.1.le,a.2.2.le⟩

lemma Line.active.even (a : I.active x) (h : x%2 = 0) : I.free x :=
  a.resolve_right (fun e => by have := e.1;omega)

lemma Line.active.odd (a : I.active x) (h : x%2 = 1) : I.edge x :=
  a.resolve_left (fun e => by have := e.1.1;omega)

lemma Line.edge.low (a : I.edge x) : I.vertex (x-1) := by
  unfold Line.edge at a
  unfold Line.vertex Line.allows;omega

lemma Line.edge.high (a : I.edge x) : I.vertex (x+1) := by
  unfold Line.edge at a
  unfold Line.vertex Line.allows;omega

lemma diff_add (I : Line) (f g : ℤ → 𝔹) :
    I.diff (f+g) = I.diff f + I.diff g := by
  funext x
  simp only [Pi.add_apply,Line.diff]
  split <;> simp [add_add_add_comm]

lemma diff_off (a : ¬I.edge x) : I.diff f x = 0 := if_neg a
lemma diff_at (a : I.edge x) : I.diff f x = f (x-1) + f (x+1) := if_pos a
lemma diff_even (a : x%2 = 0) : I.diff f x = 0 :=
  diff_off fun h => by have := h.1;omega


end Gibbs.Interval
