import Gibbs.Loop.Walls

/-! # Read a vertical parity locally and transport it across a flat strip -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

def parity (F : Frame d) (c : Bool) (s : Bits (volume d n)) (a : ℤ) :=
  vertical F c n (field F c s) a

lemma flat_field (h : (model F c n).read s = ∅) :
    Forms.diff (W F c n) (axes F) (field F c s) = 0 :=
  (flat_iff (contains F c n)).mp h

lemma field_local {X : Region d} (e : Match X s u)
    (j : x ∈ volume d n → x ∈ X) : field F c s x = field F c u x := by
  rw [field,field,input,input,limit,limit]
  split
  next h =>
    have a := contains F c n _ h.1
    rw [spin_at _ a,spin_at _ a,e ⟨_,a⟩ (j a)]
  next => rfl

lemma parity_local (e : Match (face F n a) s u) :
    parity F c s a = parity F c u a := by
  have h (z : ℤ) : field F c s (plane F a z) = field F c u (plane F a z) :=
    field_local e (fun v => mem_filter.mpr ⟨v,first _ _ _⟩)
  rw [parity,parity,vertical,vertical,funext h]

lemma parity_add (F : Frame d) (c : Bool) (s u : Bits (volume d n)) (a : ℤ) :
    parity F c (s ⊻ u) a = parity F c s a + parity F c u a := by
  simp only [parity,vertical,primitive,field,input_add,Pi.add_apply,sum_add_distrib]

lemma off_plate (s : Bits (volume d n)) (v : t = 0 ∨ t = side n) :
    field F true s (plane F a t) = 0 := by
  rw [field,input,lim_off]
  intro j
  have h := j.1 F.k
  rw [third] at h
  have o : t%2 = 0 := v.elim (fun e => by rw [e]; decide) (fun e => e ▸ side_even _)
  exact (h.even o).2 ⟨rfl,v⟩

theorem transport (h : (model F true n).read s = ∅) :
    parity F true s (side n) = parity F true s 0 :=
  stokes (flat_field h) fun _ =>
    ⟨off_plate s (Or.inl rfl),off_plate s (Or.inr rfl)⟩

lemma toggled (l : 0 < n) :
    parity F true (sheet F true n) 0 = 1 :=
  (line_flip l (ends (F := F) (c := true) (n := n)).1).trans (if_pos (Or.inl rfl))


end Gibbs.Loop
