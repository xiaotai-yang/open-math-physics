import Gibbs.Geometry.Interactions
import Gibbs.Analysis.Speed

/-!
# The cost of a commutator

At a support X the weight starts at 4 per site and grows at rate |X|.
Incident terms are charged their entire (possibly overlapping) support.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Weak
variable {d : ℕ} {Λ X Y : Region d} {D V : Interaction d}
open Real

def fee (X : Region d) : ℝ := 4 ^ X.card
def weight (X : Region d) (t : ℝ) := fee X * exp (X.card * t)

lemma fee_ge (X : Region d) : 1 ≤ fee X := one_le_pow₀ (by norm_num)
lemma fee_pos (X : Region d) : 0 < fee X := zero_lt_one.trans_le (fee_ge X)

lemma fee_union (X Y : Region d) : fee (X ∪ Y) ≤ fee X * fee Y := by
  unfold fee
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)

lemma fee_erase {i : Site d} (h : i ∈ X) : fee X = 4 * fee (X.erase i) := by
  unfold fee
  rw [← pow_succ', card_erase_add_one h]

lemma weight_pos (X : Region d) (t : ℝ) : 0 < weight X t := mul_pos (fee_pos X) (exp_pos _)

lemma weight_union (X Y : Region d) {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :
    weight (X ∪ Y) t ≤ weight X t * weight Y 1 := by
  unfold weight
  rw [mul_mul_mul_comm (fee X), ← exp_add]
  refine mul_le_mul (fee_union X Y) (exp_le_exp.mpr ?_) (exp_pos _).le
    (mul_pos (fee_pos X) (fee_pos Y)).le
  have p : ((X ∪ Y).card : ℝ) ≤ X.card + (Y.card:ℝ) := by exact_mod_cast card_union_le X Y
  apply (mul_le_mul_of_nonneg_right p h.1).trans
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _))

def allowance : ℝ := (128 * exp 1)⁻¹

lemma allowance_pos : 0 < allowance := by unfold allowance; positivity

def touching (Λ Y : Region d) := (supports Λ).filter (fun X => ¬ Disjoint X Y)

def Light (Λ : Region d) (D : Interaction d) :=
  ∀ Y ⊆ Λ, ∑ X ∈ touching Λ Y, weight X 1 * ‖D X‖ ≤ allowance * Y.card

def radius (d R : ℕ) : ℝ := allowance / ((4 * exp 1) ^ ((2*R+1)^d))

lemma radius_pos (d R : ℕ) : 0 < radius d R :=
  div_pos allowance_pos (by positivity)

theorem light_of_incident {R : ℕ} (h : RangeOn Λ D R) (i : Incident Λ D (radius d R)) :
    Light Λ D := by
  intro Y hY
  let W : ℝ := (4 * exp 1) ^ ((2*R+1)^d)
  have hp : 0 < W := by unfold W; positivity
  have u : touching Λ Y ⊆ supports Λ := filter_subset _ _
  have b := i.budget hY _ u (fun _ a => (mem_filter.mp a).2)
  calc
    _ ≤ ∑ X ∈ touching Λ Y, W * ‖D X‖ := by
      refine sum_le_sum fun X hx => ?_
      by_cases n : D X = 0
      · simp [n]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have c := small_card (h X (u hx) n) (mem_supports.mp (u hx)).1
      rw [weight, fee, exp_nat_mul, ← mul_pow]
      exact pow_le_pow_right₀ (by nlinarith [one_le_exp (show (0:ℝ) ≤ 1 by norm_num)]) c
    _ ≤ W * (radius d R * Y.card) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left b hp.le
    _ = _ := by
      change W * (allowance / W * _) = _
      rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

end Gibbs.Weak
