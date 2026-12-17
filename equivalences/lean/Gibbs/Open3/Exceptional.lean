import Gibbs.Open3.FlipCost
import Gibbs.Open3.Remainder

/-! # Absolute bounds allowing exceptional prices at the side -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open Gibbs.Bicolor hiding count
open Gibbs.Parity hiding add_zero zero_add add_self
open scoped Classical
namespace Gibbs.Open3
local infixl:64 " ⊻ " => combine
variable {d k n R L a c r : ℕ} {Λ C X Y D F P T Ω : Region d}
  {A B : Flags d} {U V : Finset (Region d)} {M N : Sensor Λ} {x : Site d}
  {Z : Code Λ} {s t b : Bits Λ} {p : Site d → ℂ} {μ : ℂ} {γ : ℝ}

namespace Bath
variable {H : Bath Λ} {I J : Sensor Λ} {q : ℝ}

open Gas Real
variable {T₀ : ℕ} {g g' : Gas.Parameters d 50 480}

variable {K b L₀ : ℝ}

def Priced (H : Bath Λ) (F : Region d) (K b : ℝ) :=
  0 ≤ b ∧ ∀ x ∈ H.code.cells, ‖H.price x‖ ≤ exp (-K + if x ∈ F then b else 0)

lemma Priced.cost (h : H.Priced F K b) (i : U ⊆ H.objects)
    (j : Packed (grid id 50) U) :
    ‖H.cost U‖ ≤ exp (-K * (flat U).card + b * F.card) := by
  rw [Bath.cost,if_pos j,Complex.norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _)
    (fun _ t => h.2 _ (flat_sub (large_sub i) t))) ?_
  rw [← exp_sum,exp_le_exp,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_comm,mul_comm b]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (show (flat U).filter (· ∈ F) ⊆ F from
      fun _ k => (mem_filter.mp k).2))) h.1

lemma ordinary_price (h : ∀ x ∈ H.code.cells, ‖H.price x‖ ≤ exp (-K)) :
    H.Priced ∅ K 0 :=
  ⟨le_rfl,fun _ i => by simpa using h _ i⟩

lemma small_ge (h : RealLaw H M) : ‖H.small M ∅‖ ≤ ‖H.sum M‖ := by
  rw [← h.sum_cost,norm_mul,Complex.norm_of_nonneg (zero_le_one.trans h.normalizes)]
  exact le_mul_of_one_le_left (norm_nonneg _) h.normalizes

lemma term_cost (h : H.Priced F K b) (r : Regular H) (m : Simple M) (u : Fits H M g.activity)
    (v : ∀ V ⊆ H.objects, Packed (grid id 50) V →
      ∑ Q ∈ book Λ, H.entry M Q V ≤ L₀ + K/2*(flat V).card)
    (i : U ⊆ H.objects) :
    ‖H.cost U * H.small M U‖ ≤ ‖H.cost ∅ * H.small M ∅‖ *
      exp (L₀ + b * F.card) * ∏ C ∈ U, priceAt (K/2) C := by
  rw [cost_empty,one_mul]
  by_cases j : Packed (grid id 50) U
  · rw [norm_mul,product_price j]
    have k : ‖H.small M U‖ = exp (∑ Q ∈ book Λ, H.entry M Q U) * ‖H.small M ∅‖ := by
      rw [ratio r m u,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (small_ne r m u _))]
    rw [k,← mul_assoc,mul_comm _ ‖H.small M ∅‖,mul_assoc ‖H.small M ∅‖]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (mul_le_mul (h.cost i j) (exp_le_exp.mpr (v _ i j)) (exp_pos _).le
      (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [cost,if_neg j,zero_mul,norm_zero]
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => (exp_pos _).le)

end Bath
end Gibbs.Open3
