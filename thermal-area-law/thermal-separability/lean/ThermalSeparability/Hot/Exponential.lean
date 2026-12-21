import ThermalSeparability.Basic

/-!
The deletion identity in the noncommutative matrix algebra.
The two Hamiltonians need not commute.
-/
noncomputable section
namespace ThermalSeparability.Hot
open Matrix Gibbs NormedSpace
open scoped Matrix.Norms.L2Operator

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev EndOp (α : Type) [Fintype α] [DecidableEq α] := Op α →L[ℝ] Op α

local instance : IsTopologicalRing (EndOp α) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (EndOp α) _

local instance : NormedAlgebra ℚ (EndOp α) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

def L (A : Op α) : EndOp α := ContinuousLinearMap.mul ℝ (Op α) A
def R (A : Op α) : EndOp α := (ContinuousLinearMap.mul ℝ (Op α)).flip A
def insertGen (A B : Op α) := L A + R (-B)

theorem insert_apply (A B X : Op α) : insertGen A B X = A * X - X * B := by
  change A * X + X * (-B) = _
  rw [Matrix.mul_neg,sub_eq_add_neg]

theorem pow_L (A X : Op α) (m : ℕ) : (L A ^ m) X = A ^ m * X := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' A, ContinuousLinearMap.mul_apply, ih, Matrix.mul_assoc]
    rfl

theorem pow_R (A X : Op α) (m : ℕ) : (R A ^ m) X = X * A ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ A, ContinuousLinearMap.mul_apply, ih, ← Matrix.mul_assoc]
    rfl

theorem exp_at (D : EndOp α) (X : Op α) :
    HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ • (D ^ m) X) (exp D X) := by
  let ev := ContinuousLinearMap.apply ℝ (Op α) X
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) D).map ev ev.continuous

theorem exp_L (A X : Op α) : exp (L A) X = exp A * X := by
  apply (exp_at (L A) X).unique
  simpa only [pow_L, smul_mul_assoc] using
    (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_right X

theorem exp_R (A X : Op α) : exp (R A) X = X * exp A := by
  apply (exp_at (R A) X).unique
  simpa only [pow_R, mul_smul_comm] using
    (exp_series_hasSum_exp' (𝕂 := ℝ) A).mul_left X

theorem insert_exp (A B : Op α) : exp (insertGen A B) 1 * exp B = exp A := by
  have hc : Commute (L A) (R (-B)) := by
    apply ContinuousLinearMap.ext
    intro X
    exact (Matrix.mul_assoc A X (-B)).symm
  have he : exp (-B) * exp B = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left, neg_add_cancel, exp_zero]
  have hs : exp (L A + R (-B)) = exp (L A) * exp (R (-B)) :=
    NormedSpace.exp_add_of_commute (𝔸 := EndOp α) (x := L A) (y := R (-B)) hc
  rw [insertGen, hs, ContinuousLinearMap.mul_apply, exp_L,exp_R, one_mul,
    Matrix.mul_assoc, he, mul_one]

theorem insert_sum (A B : Op α) (F : Op α →ₗ[ℝ] ℝ) :
    HasSum (fun n : ℕ => ((n+1).factorial : ℝ)⁻¹ *
      F (((insertGen A B)^(n+1)) 1 * exp B)) (F (exp A) - F (exp B)) := by
  have h := (exp_at (insertGen A B) 1).mul_right (exp B)
  rw [insert_exp] at h
  have t := h.map F F.continuous_of_finiteDimensional
  simp only [Function.comp_def, smul_mul_assoc, map_smul, smul_eq_mul] at t
  simpa only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,pow_zero,
    ContinuousLinearMap.one_apply] using (hasSum_nat_add_iff' 1).mpr t

end ThermalSeparability.Hot
