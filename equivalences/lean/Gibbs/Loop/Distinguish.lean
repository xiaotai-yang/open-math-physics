import Gibbs.Loop.Transport

/-! # A distant half sheet is distinguishable using only the wall tube -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}

lemma membrane_off (F : Frame d) (n : ℕ) (a : ℤ) (q : t%2 = 0) :
    wave F false n (plane F a t) = 0 := by
  have o : ¬raised F false n (plane F a t) := by
    intro v
    have j := v.1
    rw [third] at j
    have := level_odd n
    omega
  simp [wave,field,input,limit,spins,sheet,Gauge.val,o]

lemma insulated_wall (h : Match (wall F n) s (sheet F false n)) :
    insulated F n (field F false s) := by
  intro x
  exact ⟨(field_local h (fun i => mem_filter.mpr ⟨i,Or.inr (Or.inr (Or.inl (third _ _ _)))⟩)).trans
    (membrane_off _ _ _ (by decide)),
    (field_local h (fun i => mem_filter.mpr ⟨i,Or.inr (Or.inr (Or.inr (third _ _ _)))⟩)).trans
    (membrane_off _ _ _ (side_even n))⟩

lemma incompatible (l : 0 < n) (h : Match (wall F n) s (sheet F false n))
    (q : (model F false n).read s = ∅) : False := by
  have e : parity F false s (side n) = parity F false s 0 :=
    stokes (flat_field q) (insulated_wall h)
  rw [parity_local (h.shrink (at_wall (Or.inr rfl))),
    parity_local (h.shrink (at_wall (Or.inl rfl)))] at e
  change vertical F false n (wave F false n) _ = vertical F false n (wave F false n) _ at e
  have k := ends (F := F) (c := false) (n := n) (i := F.i)
  rw [line_flip l k.2,line_flip l k.1,if_pos (Or.inr (level_between l).2),
    if_neg (by simp [not_lt.mpr (level_between l).1.le])] at e
  exact one_ne_zero e

def outer (F : Frame d) (n : ℕ) := tube (volume d n) (wall F n) n

theorem distinguish (l : 0 < n) (o : Good (model F false n) 50 n s)
    (v : Good (model F false n) 50 n u) :
    ¬Match (outer F n) s (u ⊻ sheet F false n) := by
  intro e
  have b := wide F l
  have p := fixes F false n
  have j : Decode.Distant (model F false n) (sheet F false n) (wall F n) n :=
    fun _ i _ h a => separated l _ i _ h (a.mono (by omega))
  have k := decoding (contains F false n) l b p o v e j
  have r := flat_corrected b p o
  have t := flat_corrected b p v
  apply incompatible (F := F) (s := corrected (model F false n) s ⊻ corrected (model F false n) u) l
  · intro x i
    unfold model
    rw [at_add,k x i,Parity.swap _ (sheet F false n),at_add,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
  · rw [Code.plus,r,t,symmDiff_self];rfl


end Gibbs.Loop
