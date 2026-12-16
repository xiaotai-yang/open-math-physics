import Gibbs.Peierls.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# An imaginary field on a single row

At field π/(n+1) the phase would be minus one if the whole row agreed.
Compare to the spin at the first site, using the mean number of disagreements.
-/
noncomputable section
namespace Gibbs.Peierls
open Finset Real
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {f : Ω → Spins n}

def mag (σ : Spins n) : ℝ := ∑ i : Index n, spin (σ (i,0))
def field (n : ℕ) : ℝ := π / ((n:ℝ)+1)

lemma mag_reverse (σ : Spins n) : mag (reverse σ) = -mag σ := by
  simp only [mag,reverse_apply,spin_reverse,sum_neg_distrib]

lemma field_pos (n : ℕ) : 0 < field n := by unfold field;positivity

lemma field_mul (n : ℕ) : field n * ((n:ℝ)+1) = π := div_mul_cancel₀ _ (by positivity)

lemma compare_site (σ : Spins n) (i : Index n) :
    weight σ * |spin (σ (i,0)) - spin (σ (0,0))| = 2 * disagree i σ := by
  unfold disagree spin
  cases σ (i,0) <;> cases σ (0,0) <;> norm_num <;> ring

lemma compare_mag (σ : Spins n) :
    weight σ * |mag σ - ((n:ℝ)+1)*spin (σ (0,0))| ≤
      2 * ∑ i : Index n, disagree i σ := by
  have t : ∑ _i : Index n, spin (σ (0,0)) = ((n:ℝ)+1)*spin (σ (0,0)) := by
    simp [Index]
  rw [mag,← t,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (weight_pos _).le).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => (compare_site σ i).le

lemma phase_compare (σ : Spins n) :
    weight σ * (cos (field n * mag σ) + 1) ≤
       field n * (2 * ∑ i : Index n, disagree i σ) := by
  have u : cos (π * spin (σ (0,0))) = -1 := by
    cases σ (0,0) <;> simp [spin]
  have v := abs_cos_sub_cos_le (field n * mag σ) (π * spin (σ (0,0)))
  rw [u,sub_neg_eq_add,show field n * mag σ - π * spin (σ (0,0)) =
    field n * (mag σ - ((n:ℝ)+1)*spin (σ (0,0))) by
      rw [mul_sub,← mul_assoc,field_mul],abs_mul,abs_of_pos (field_pos _)] at v
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans v) (weight_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (compare_mag σ) (field_pos _).le

lemma FlipSymmetry.phase_negative (p : FlipSymmetry f) :
    raw f (fun σ => cos (field n * mag σ)) ≤ 0 := by
  have z := sum_le_sum (s := univ) fun ω _ => phase_compare (f ω)
  simp only [mul_add,mul_one,sum_add_distrib,← mul_sum] at z
  have w : ∑ ω, ∑ i : Index n, disagree i (f ω) ≤
      ((n:ℝ)+1)*((1/64) * mass f) := by
    rw [sum_comm]
    refine (sum_le_sum fun i _ => peierls p i).trans ?_
    simp [Index,mass]
  have r : 0 ≤ mass f := sum_nonneg fun _ _ => (weight_pos _).le
  have u := z.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w zero_le_two) (field_pos n).le)
  change raw f (fun σ => cos (field n * mag σ)) + mass f ≤ _ at u
  have y := mul_le_mul_of_nonneg_right pi_le_four r
  have v := congrArg (fun t => t * mass f) (field_mul n)
  dsimp only at v
  linarith

end Gibbs.Peierls
