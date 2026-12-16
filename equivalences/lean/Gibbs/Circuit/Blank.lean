import Gibbs.Circuit.Damage

/-! # Select the loop origin at the seam through the observed square -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks
open scoped Classical
namespace Gibbs.Circuit
local notation "𝔹" => ZMod 2
variable {c d z : Pt} {p q : Dir} {g : Gate} {x y l r : ℤ} {e : Edge}
  {j t : Test} {s u : Source} {w : Style} {a : Assignment} {f : Canvas}
variable {o : Test → 𝔹}

variable {D : Finset Pt}

def Close (z c : Pt) := z.1 ≤ c.1 ∧ c.1 ≤ z.1+1 ∧ z.2 ≤ c.2 ∧ c.2 ≤ z.2+1
def offset (w : Style) (g : Gate) (a : Assignment) (z : Pt) (t : Test) :=
  if z.1 ≤ col t ∧ col t ≤ z.1+1 then tally w g a t (z.2+1) else 0

def Hidden (w : Style) (g : Gate) (a : Assignment) (D : Finset Pt) :=
  ∀ s ∈ mark w D, used g s → a s = 0

lemma Hidden.skip (h : Hidden w g a D) (i : c ∈ D) (t : Test) :
    addAt w g a t c.2 = 0 := by
  apply sum_eq_zero
  intro s _
  split
  · rename_i e
    by_cases u : used g s
    · have j : s ∈ mark w D := mem_filter.mpr ⟨(listed _).property s,c,i,Or.inr e⟩
      rw [h s j u,increment_zero]
    · exact increment_off u _ _
  · rfl

lemma Hidden.equal (h : Hidden w g a D) (i : c ∈ D) (t : Test) (e : Close z c)
    (b : Bool) : tally w g a t (c.2+up b) = tally w g a t (z.2+1) := by
  have l := eq_of_double ((tally_step w g a t c.2).trans (h.skip i t))
  have k := highlow b
  unfold Close at e
  have u (y : ℤ) (m : c.2 ≤ y) (n : y ≤ c.2+1) : tally w g a t y = tally w g a t c.2 := by
    rcases (show y = c.2 ∨ y = c.2+1 by omega) with rfl|rfl
    · rfl
    · exact l.symm
  exact (u _ (by omega) (by omega)).trans (u _ (by omega) (by omega)).symm

lemma off_origin (a : Assignment) (k : check g a t = 0) (e : Close z c)
    (l : Rail t (tap c p)) (h : ¬Main t c) : offset w g a z t = 0 := by
  unfold offset
  split
  · rename_i b
    have := plenty
    unfold Close at e
    have v : c.2 ≤ 25*B ∨ 75*B ≤ c.2 := by
      unfold Main at h
      rcases side_cases p with rfl|rfl|rfl|rfl <;>
        simp only [left,right,down,high,loop_v,loop_h] at l <;> omega
    rcases v with x|x
    · exact entry _ _ _ _ (by omega)
    · exact (exit_tally _ _ _ _ (by omega)).trans k
  · rfl


end Gibbs.Circuit
