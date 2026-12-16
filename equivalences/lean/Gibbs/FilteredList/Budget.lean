import Gibbs.FilteredList.Weight

/-! # One scale chosen independently of both Hilbert space dimensions -/
noncomputable section
open Real Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.FilteredList
open Rows Parent Binning Envelope
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {P A : Op μ} {Y : Matrix μ κ ℂ} {r δ T a b c K ε : ℝ}
  {d p q n : ℕ} {H : Sample d} {F : Family d} {x : Site d} {Λ : Region d}
  {B : Bins r δ}

variable [Fintype ι]

def scale (d : ℕ) (ι : Type) [Fintype ι] (C : ℝ) :=
  1+2*((Fintype.card ι * Weight.budget d)*C^2)

lemma scale_pos (d : ℕ) (ι : Type) [Fintype ι] (C : ℝ) : 0 < scale d ι C := by
  have k := Weight.budget_pos d
  unfold scale
  positivity

lemma load_le (C : ↥Λ × ι → Op μ) (k : ∀ i, ‖C i‖ ≤ a) (x : Site d)
    (v : Weight.step d ≤ q+q) :
    load C (coeff x q (scale d ι a)) ≤ 1/2 := by
  let K := scale d ι a
  have h : 0 < K := scale_pos _ _ _
  calc
    _ ≤ ∑ i, coeff x q K i * a^2 := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (k i) _) (coeff_pos h _ _ _).le
    _ ≤ ((K^2)⁻¹ * (Fintype.card ι * Weight.budget d)) * a^2 := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (total Λ ι x v K) (sq_nonneg _)
    _ ≤ 1/2 := by
      rw [mul_assoc,inv_mul_le_iff₀ (sq_pos_of_pos h)]
      have p : 0 ≤ ((Fintype.card ι * Weight.budget d)*a^2) :=
        mul_nonneg (mul_nonneg (by positivity) (Weight.budget_pos _).le) (sq_nonneg _)
      unfold K scale
      nlinarith [sq_nonneg ((Fintype.card ι * Weight.budget d)*a^2)]

end Gibbs.FilteredList
