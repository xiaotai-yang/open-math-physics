import Gibbs.Loop.Column

/-! # There is a macroscopic gap between the changed column and the measurement -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

def wall (F : Frame d) (n : ℕ) :=
  (volume d n).filter fun x => x F.i = 0 ∨ x F.i = (side n : ℤ) ∨ x F.k = 0 ∨ x F.k = (side n : ℤ)

def face (F : Frame d) (n : ℕ) (a : ℤ) := (volume d n).filter fun x => x F.i = a

lemma wall_sub (F : Frame d) (n : ℕ) : wall F n ⊆ volume d n := filter_subset _ _
lemma face_sub (F : Frame d) (n : ℕ) (a : ℤ) : face F n a ⊆ volume d n := filter_subset _ _

lemma endpoints (F : Frame d) (n : ℕ) :
    (face F n 0).Nonempty ∧ (face F n (side n)).Nonempty := by
  have u : (0:ℤ) ≤ side n := by omega
  exact ⟨⟨plane F 0 0,mem_filter.mpr ⟨inside le_rfl u le_rfl u,first _ _ _⟩⟩,
    ⟨plane F (side n) 0,mem_filter.mpr ⟨inside u le_rfl le_rfl u,first _ _ _⟩⟩⟩

lemma at_wall (v : a = 0 ∨ a = side n) : face F n a ⊆ wall F n := by
  intro x h
  obtain ⟨l,q⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨l,by rw [q];tauto⟩

lemma wall_nonempty (F : Frame d) (n : ℕ) : (wall F n).Nonempty :=
  (endpoints F n).1.mono (at_wall (Or.inl rfl))

lemma separated (_h : 0 < n) :
    Apart (500*n) (wall F n) ((model F false n).read (sheet F false n)) := by
  intro x i y j r
  have v := r F.i
  have l := r F.k
  obtain ⟨a,b,_⟩ := column j
  have e := (mem_filter.mp i).2
  unfold side at e
  unfold level at a b
  omega

lemma opposite (F : Frame d) (n : ℕ) (l : 0 < n) :
    Apart n (tube (volume d n) (face F n 0) n)
      (tube (volume d n) (face F n (side n)) n) := by
  intro x a y b h
  obtain ⟨_,p,u,i⟩ := mem_hood.mp a
  obtain ⟨_,q,v,j⟩ := mem_hood.mp b
  have t := ((i.trans h).trans j.symm) F.i
  rw [(mem_filter.mp u).2,(mem_filter.mp v).2] at t
  unfold side at t
  omega


end Gibbs.Loop
