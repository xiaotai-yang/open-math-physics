import Gibbs.Blocks.Colors
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Action.Defs

/-! # Only a bounded number of extra marks are needed at the fine scale -/
noncomputable section
open Finset
namespace Gibbs.Blocks

variable {s r k : ℕ} {x y z : ℤ} {m : Finset ℤ}

def ends (s : ℕ) (z : ℤ) : Finset ℤ :=
  (Icc (-6:ℤ) 7).image fun j => (slot s z + j) * (100*s:ℤ)

def refineMarks (m : Finset ℤ) (s : ℕ) := m ∪ m.biUnion (ends s)

lemma original_marks : m ⊆ refineMarks m s := subset_union_left

lemma bounded_marks (m : Finset ℤ) (s : ℕ) :
    (refineMarks m s).card ≤ 15*m.card := by
  have g (z : ℤ) : (ends s z).card ≤ 14 := card_image_le.trans (by decide)
  have p := (card_biUnion_le (s:=m) (t:=ends s)).trans
    (sum_le_sum (fun z _ => g z))
  rw [sum_const,smul_eq_mul] at p
  exact (card_union_le _ _).trans (by omega)

lemma slot_bound (h : 0 < s) (a : close (500*s) x z) :
    -6 ≤ slot s x - slot s z ∧ slot s x - slot s z ≤ 6 := by
  have u := between h x
  have v := between h z
  unfold close at a
  unfold edge at u v
  have p : 0 < (100*s:ℤ) := by omega
  have k (i j : ℤ) (b : i * (100*s:ℤ) ≤ j * (100*s:ℤ) + 600*s) : i ≤ j + 6 := by
    apply le_of_mul_le_mul_right _ p
    rw [add_mul]
    omega
  have e := k (slot s x) (slot s z) (by omega)
  have f := k (slot s z) (slot s x) (by omega)
  omega

lemma has_ends (h : 0 < s) (a : leave m s x) :
    edge s x ∈ refineMarks m s ∧ edge s x + 100*s ∈ refineMarks m s := by
  obtain ⟨z,t,e⟩ := near_mark h a
  have u := slot_bound h e
  have q : ends s z ⊆ refineMarks m s :=
    fun _ b => mem_union_right _ (mem_biUnion.mpr ⟨z,t,b⟩)
  refine ⟨q (mem_image.mpr ⟨slot s x-slot s z,mem_Icc.mpr (by omega),?_⟩),
    q (mem_image.mpr ⟨slot s x-slot s z+1,mem_Icc.mpr (by omega),?_⟩)⟩ <;> unfold edge <;> ring

lemma still_inside (h : 0 < s) (a : leave m s x) (b : far (refineMarks m s) (100*k) x)
    (e : close (17*k) x y) : leave m s y := by
  obtain ⟨v,u⟩ := has_ends h a
  have l := b _ v
  have r := b _ u
  have t := between h x
  unfold close at l r e
  have q := between h y
  have w : slot s y = slot s x := by
    have p : 0 < (100*s:ℤ) := by omega
    apply le_antisymm
    · by_contra! z
      have g := mul_le_mul_of_nonneg_right (show slot s x+1 ≤ slot s y by omega) p.le
      rw [add_mul,one_mul] at g
      unfold edge at *
      omega
    · by_contra! z
      have g := mul_le_mul_of_nonneg_right (show slot s y+1 ≤ slot s x by omega) p.le
      rw [add_mul,one_mul] at g
      unfold edge at *
      omega
  unfold leave early late edge
  rw [w]
  exact a

end Gibbs.Blocks
