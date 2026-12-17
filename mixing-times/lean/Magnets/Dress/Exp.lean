import Magnets.Dress.Result

/-! # Dimension-free control of the small rotations -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets


open scoped ComplexOrder MatrixOrder
namespace Chiral
variable {μ : Type} [Fintype μ] [DecidableEq μ]
  {ρ σ τ ω : State μ} {D : Energy μ} {A B F G U H : Op μ} {z b a : ℝ}

open Purity
variable {L N R T X Y P V W Z C : Op μ} {δ ε c m t k w : ℝ} {v u : Gate μ}


namespace Dress

variable [Nonempty μ]

lemma tail (A : Op μ) (h : ‖A‖ ≤ m) (s : 0 ≤ δ) (t : δ ≤ 1) (k : ℕ) :
    ‖NormedSpace.exp ((δ:ℂ) • A) - ∑ n ∈ range k,
      ((n.factorial:ℝ)⁻¹) • (((δ:ℂ) • A)^n)‖ ≤ exp m * δ^k := by
  have a := (hasSum_nat_add_iff' k).mpr
    (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ((δ:ℂ) • A))
  have b := (hasSum_nat_add_iff' k).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) m)
  have u := (norm_nonneg _).trans h
  rw [exp_eq_exp_ℝ]
  apply le_trans (a.norm_le_of_bounded (b.mul_right (δ^k)) ?_)
  · exact mul_le_mul_of_nonneg_right (sub_le_self _
      (sum_nonneg fun _ _ => smul_nonneg (by positivity) (by positivity))) (by positivity)
  intro i
  dsimp only
  have j := pow_le_pow_of_le_one s t (Nat.le_add_left k i)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)).trans ?_
  rw [norm_scale s,mul_pow,mul_comm (δ^_),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _)
    j (by positivity) (by positivity)) (by positivity)

omit [Nonempty μ] [DecidableEq μ] [Fintype μ] in
lemma real_unit (A : Op μ) : (1:ℝ) • A = A := one_smul ℝ A

lemma short_exp (A : Op μ) (h : ‖A‖ ≤ m) (s : 0 ≤ δ) (t : δ ≤ 1) :
    ‖NormedSpace.exp ((δ:ℂ) • A) - 1‖ ≤ exp m * δ := by
  simpa only [sum_range_succ,sum_range_zero,zero_add,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,pow_one,real_unit] using tail A h s t 1

lemma exp_error (A : Op μ) (h : ‖A‖ ≤ m) (s : 0 ≤ δ) (t : δ ≤ 1) :
    ‖NormedSpace.exp ((δ:ℂ) • A) - 1 - (δ:ℂ) • A‖ ≤ exp m * δ^2 := by
  rw [sub_sub]
  simpa only [sum_range_succ,sum_range_zero,zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,inv_one,pow_zero,pow_one,real_unit] using tail A h s t 2

end Dress
end Chiral
end Magnets
