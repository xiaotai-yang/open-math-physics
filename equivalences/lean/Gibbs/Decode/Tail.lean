import Gibbs.Decode.Occupation

/-! # Exponential cost of a large connected defect set -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical symmDiff
namespace Gibbs.Decode
local infixl:64 " ⊻ " => combine
variable {d R L n a : ℕ} {Λ A B C S T X Y : Region d}
  {x y z : Site d} {Z : Code Λ} {p : ℝ} {s t u : Bits Λ}

def large (Λ : Region d) (R n : ℕ) :=
  (chunks (grid id R) Λ).filter fun C => n ≤ C.card

def Good (Z : Code Λ) (R n : ℕ) (s : Bits Λ) :=
  ∀ C ∈ parts (grid id R) (Z.read s), C.card < n

lemma paid (c : Scale d R L) (o : 0 ≤ p) (q : p ≤ c.q) (h : C ∈ large Λ R n) :
    p^C.card ≤ Polymer.weight c.s C * Real.exp (-n : ℝ) := by
  obtain ⟨u,t⟩ := mem_filter.mp h
  have a := c.price_le (mem_chunks.mp u).2.1
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  apply le_trans _ a
  have y : p^C.card ≤ Polymer.weight c.q C := pow_le_pow_left₀ o q _
  apply mul_le_mul (y.trans (le_mul_of_one_le_left (pow_nonneg c.pos.le _) (by norm_num)))
    (Real.exp_le_exp.mpr _) (Real.exp_pos _).le
    (mul_nonneg (by norm_num) (pow_nonneg c.pos.le _))
  unfold size
  have i : (n:ℝ) ≤ C.card := Nat.cast_le.mpr t
  linarith

lemma counts (c : Scale d R L) (Λ : Region d) (n : ℕ) :
    ∑ C ∈ large Λ R n, Polymer.weight c.s C ≤ Λ.card := by
  have g : Sparse id Λ := by
    intro x
    apply le_trans (card_le_card (t := {x}) ?_) (by simp)
    exact fun _ i => mem_singleton.mpr (mem_filter.mp i).2
  apply le_trans _ (c.incident g Λ)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg c.s0.le _)
  intro C i
  have t := (mem_filter.mp i).1
  obtain ⟨f,u⟩ := mem_chunks.mp t
  obtain ⟨x,j⟩ := u.1
  exact mem_filter.mpr ⟨t,_,f j,x,j,near_self _ _⟩

lemma tail (c : Scale d R L) (o : 0 ≤ p) (u : p ≤ c.q) (Λ : Region d) (n : ℕ) :
    ∑ C ∈ large Λ R n, p^C.card ≤ (Λ.card:ℝ) * Real.exp (-n : ℝ) := by
  apply le_trans (sum_le_sum fun _ i => paid c o u i)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (counts c Λ n) (Real.exp_pos _).le


end Gibbs.Decode
