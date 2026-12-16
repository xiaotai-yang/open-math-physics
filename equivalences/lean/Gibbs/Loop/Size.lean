import Gibbs.Loop.Test
import Gibbs.Analysis.Absorb

/-! # Choosing a single volume after the proposed decay constants -/
noncomputable section
open Finset Function Gibbs.Interval Gibbs.Forms Gibbs.Gauge Gibbs.Decode
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Loop
local notation "𝔹" => LineValue
local infixl:64 " ⊻ " => combine
variable {d n : ℕ} {x y z : Site d} {a t : ℤ}
variable {F : Frame d} {c : Bool} {s u v : Bits (volume d n)} {f g : Forms.Field d}
open Matrix
open scoped Matrix.Norms.L2Operator
variable {K : ℝ}

lemma grows (d : ℕ) {C b ε : ℝ} (j : 0 < C) (h : 0 < b) (e : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      C * (volume d n).card * Real.exp (-b*n) ≤ ε := by
  obtain ⟨U,u,v⟩ := poly_exp d (show (0:ℝ) ≤ 2000 by norm_num) h
  obtain ⟨N,p⟩ := exp_eventually_small (mul_pos j u) (half_pos h) e
  refine ⟨N,fun n l => ?_⟩
  have a : ((volume d n).card:ℝ) = (1+2000*(n:ℝ))^d := by
    rw [volume,cube_card,side]
    push_cast
    rw [add_comm]
  rw [a,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (v _ (Nat.cast_nonneg n)) j.le).trans
    (by rw [← mul_assoc];exact p n l)

lemma accuracy (P : Polymer.Scale d 50 480) (v : Real.exp (-K) ≤ P.q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ F : Frame d, ∀ c, Signals.Accurate (model F c n) (Real.exp (-K)) n := by
  obtain ⟨N,g⟩ := grows d zero_lt_one zero_lt_one (by norm_num : (0:ℝ) < 1/16)
  refine ⟨N,?_⟩
  intro n h F c
  have l := g n h
  rw [one_mul,neg_one_mul] at l
  exact ⟨Real.exp_pos _,(reliable _ P (Real.exp_pos _) v n).trans
    (mul_le_mul_of_nonneg_right l (total_pos _ (Real.exp_pos _)).le)⟩

lemma growth_two {C b : ℝ} (d : ℕ) (j : 0 < C) (h : 0 < b) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (X Y : Region d), X ⊆ volume d n → Y ⊆ volume d n →
      C * X.card * Y.card * Real.exp (-b*n) ≤ 1/4 := by
  obtain ⟨N,p⟩ := grows (d+d) j h (by norm_num : (0:ℝ) < 1/4)
  refine ⟨N,?_⟩
  intro n l X Y x y
  apply le_trans _ (p n l)
  have g : X.card * Y.card ≤ (volume (d+d) n).card := by
    apply le_trans (Nat.mul_le_mul (card_le_card x) (card_le_card y))
    rw [volume,volume,cube_card,cube_card,pow_add]
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left _ j.le) (Real.exp_pos _).le
  exact_mod_cast g


end Gibbs.Loop
