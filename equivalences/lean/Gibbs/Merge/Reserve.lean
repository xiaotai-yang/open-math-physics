import Gibbs.Merge.Budget

/-! # Exponential slack for the finite nonvanishing lemma -/
noncomputable section
open Finset Gibbs.Dilute Gibbs.Polymer
open scoped Classical
namespace Gibbs.Merge
variable {α : Type} [DecidableEq α] {d b k n m : ℕ} {loc : α → Site d}
  {x y : α} {S T A B C : Finset α} {P Q : Finset (Finset α)} {X Y : Region d}

def activity (d b k : ℕ) := price d b k / Real.exp 2 / 2

lemma activity_pos (d b k : ℕ) : 0 < activity d b k :=
  half_pos (div_pos (price_pos _ _ _) (Real.exp_pos _))

omit [DecidableEq α] in
lemma rate (h : A.Nonempty) :
    Polymer.weight (activity d b k) A * Real.exp (2*Polymer.size A) ≤
      Polymer.weight (price d b k) A / 2 := by
  have e : (2:ℝ) ≤ 2^A.card := le_self_pow₀ (by norm_num) (card_pos.mpr h).ne'
  unfold Polymer.weight Polymer.size activity
  rw [mul_comm (2:ℝ),Real.exp_nat_mul,div_pow,div_pow,div_right_comm,
    div_mul_cancel₀ _ (pow_pos (Real.exp_pos _) _).ne']
  exact div_le_div_of_nonneg_left (pow_nonneg (price_pos _ _ _).le _) zero_lt_two e

lemma reserve (u : Sparse loc S) (b k : ℕ) :
    Reserve (contacts loc b k) (animals loc b k S) (Polymer.weight (activity d b k))
      (Polymer.weight (price d b k)) Polymer.size :=
  ⟨fun _ _ => pow_nonneg (activity_pos _ _ _).le _,
   fun _ _ => pow_nonneg (price_pos _ _ _).le _,
   fun _ _ => pow_le_one₀ (price_pos _ _ _).le (price_le _ _ _),
   fun _ i => rate (belonging.mp i).2.some,budget u b k⟩


end Gibbs.Merge
