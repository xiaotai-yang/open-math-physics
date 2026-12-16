import Gibbs.Noisy.Report

/-! # The mass of disagreeing reports is at most one thirty-second of the total -/
noncomputable section
open Finset Gibbs.Relay Gibbs.Tracks Gibbs.Tiles Gibbs.Physical
open Gibbs.Parity hiding zero_add add_zero add_self
open scoped Classical symmDiff
open Gibbs.Words Gibbs.Votes
open Gibbs.Terminals
namespace Gibbs.Noisy
local notation "𝔹" => ZMod 2
local infixl:64 " ⊻ " => Gibbs.Parity.combine
variable {c d z y : Pt} {p q : Dir} {g : Gate} {w : Style} {f u : Canvas}
  {a b : Bool} {e : Edge} {i j n k : ℕ} {M T : Pt → Region 2}
  {X Y Λ U V A E : Region 2} {s v : Bits Λ} {m : Site 2} {R : Rule} {G : Pt → Gate}
  {F H : Finset (Region 2)} {ε β δ K : ℝ}
variable {x t : ℤ} {v₀ : Tape} {s₀ t₀ : Bits (square k)}
variable {r₁ r₂ : Bits (ends k)} {I J : Finset ↥(ends k)}
open Gibbs.Decode hiding total

def joint (β : ℝ) (s : Bits (square k)) (v : Bits (ends k)) :=
  price (model k) β s * price (rawCode _) β v

def mass (k : ℕ) (β : ℝ) := Decode.total (model k) β * Decode.total (rawCode (ends k)) β

def wrong (β : ℝ) (s : Bits (square k)) (v : Bits (ends k)) :=
  if Equal k (report s v) then 0 else joint β s v

def lost (k : ℕ) (β : ℝ) := ∑ s : Bits (square k), ∑ v : Bits (ends k), wrong β s v

lemma cover {x y : ℝ} {A B C : Prop} (hx : 0 < x) (hy : 0 < y)
    (r : ¬B → ¬C → A) :
    (if A then 0 else x*y) ≤ (if B then x else 0)*y + x*(if C then y else 0) := by
  have := mul_pos hx hy
  by_cases b : B
  · rw [if_pos b]; split_ifs <;> simp <;> linarith
  by_cases c : C
  · rw [if_neg b,if_pos c,zero_mul,zero_add]
    split <;> linarith
  rw [if_neg b,if_neg c,if_pos (r b c),zero_mul,mul_zero,zero_add]

lemma loss_point (p : 0 < β) (s : Bits (square k)) (v : Bits (ends k)) :
    wrong β s v ≤
      (if Hit k faults ((model k).read s) then price (model k) β s else 0) *
        price (rawCode _) β v +
      price (model k) β s *
        (if Hit k (touched k) ((rawCode _).read v) then price (rawCode _) β v else 0) := by
  exact cover (price_pos _ p _) (price_pos _ p _) (fun h e => agree h e)

lemma union_bound {α γ : Type} [Fintype α] [Fintype γ] {x u : α → ℝ} {y v : γ → ℝ}
    {w : α → γ → ℝ} (hx : 0 < ∑ i, x i) (hy : 0 < ∑ j, y j)
    (hu : ∑ i, u i ≤ (1/64)*∑ i, x i) (hv : ∑ j, v j ≤ (1/64)*∑ j, y j)
    (h : ∀ i j, w i j ≤ u i * y j + x i * v j) :
    ∑ i, ∑ j, w i j ≤ (1/32)*((∑ i, x i) * ∑ j, y j) := by
  have a := mul_le_mul_of_nonneg_right hu hy.le
  have b := mul_le_mul_of_nonneg_left hv hx.le
  apply le_trans (sum_le_sum (fun i _ => sum_le_sum fun j _ => h i j))
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  linarith

theorem loss (t : Strong K) (k : ℕ) :
    lost k (Real.exp (-K)) ≤ (1/32)*mass k (Real.exp (-K)) := by
  have h := Terminals.error t k
  have f := noise_error t k
  rw [losses,sum_filter] at h f
  exact union_bound (total_pos (model k) t.2.pos) (total_pos (rawCode (ends k)) t.2.pos)
    h f (loss_point t.2.pos)

end Gibbs.Noisy


