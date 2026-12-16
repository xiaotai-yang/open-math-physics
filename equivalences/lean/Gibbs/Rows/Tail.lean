import Gibbs.Rows.Shift

/-! # An operator norm tail independent of the volume -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}
variable {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι]
  {D : Energy μ} {A B Y P : Op μ}
open Ordered
variable {d R n : ℕ} {Λ S : Region d} {V : Interaction d} {J r T : ℝ}
  {H : Energy (Bits Λ)} {Z : Op (Bits Λ)}

def width (d R : ℕ) (J : ℝ) := (1/2)/(scale d R J+1)
def front (r : ℝ) := base*2*exp (r^2)

lemma width_pos (d R : ℕ) (j : 0 ≤ J) : 0 < width d R J :=
  div_pos (by norm_num) (add_pos_of_nonneg_of_pos (scale_nonneg _ _ j) zero_lt_one)

lemma front_pos (r : ℝ) : 0 < front r := by have p := base_pos;unfold front;positivity

lemma seed_strip (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (i : Incident Λ V J) (j : 0 ≤ J)
    (u : Λ × Axis) (a : |s| ≤ width d R J) : ‖H.slide s (onsite Λ u)‖ ≤ 2 := by
  have p := scale_nonneg d R j
  apply strip p
  · exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg s)).trans ((le_div_iff₀ (by positivity)).mp a)
  intro n
  rw [h]
  have b := iterated k i j n (singleton_subset_iff.mpr u.1.property)
    (Supported.onsite u.1 (mem_singleton_self _) u.2)
    (n := 1) (by rw [card_singleton,one_mul];exact Nat.succ_le_of_lt (by positivity))
  rw [Nat.one_ascFactorial,onsite_norm,mul_one] at b
  exact b

lemma seed_decay (h : H.mat = total Λ V) (k : RangeOn Λ V R)
    (i : Incident Λ V J) (j : 0 ≤ J) (p : Λ × Axis) (u : ℝ) :
    ‖band H (onsite Λ p) u‖ ≤ front (width d R J) * exp (-width d R J * |u|) := by
  let r := width d R J
  have hr : 0 < r := width_pos d R j
  obtain ⟨s,e,f⟩ : ∃ s : ℝ, |s| = r ∧ s*u = r*|u| := by
    rcases le_total 0 u with c|c
    · exact ⟨r,abs_of_pos hr,by rw [abs_of_nonneg c]⟩
    exact ⟨-r,by rw [abs_neg,abs_of_pos hr],by rw [abs_of_nonpos c,neg_mul,mul_neg]⟩
  have v := seed_strip h k i j p e.le
  have y : s^2 = r^2 := by rw [←sq_abs s,e]
  rw [tail_identity H _ s,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((band_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left v base_pos.le)) (exp_nonneg _)).trans_eq
  rw [neg_mul,f,y,exp_add,front,neg_mul]
  unfold r
  ring

end Rows
end Gibbs
