import Magnets.Wave.Step

/-! # The final projection has a fixed cost, independent of volume -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

variable {n : ℕ} {c w r z δ H : ℝ} {S U V W : Op μ}

def survival (n : ℕ) := ((4:ℝ)⁻¹)^(n+1)

lemma survival_pos (n : ℕ) : 0 < survival n := by unfold survival; positivity

lemma clip_norm_fixed (e : ∀ t, D.slide t S = S) (s : ℝ) (n : ℕ)
    (T : Op μ →ₗ[ℂ] Op μ) :
    matHsNorm (T (clip D s 1 (n+1) S)) = survival n * matHsNorm (T S) := by
  rw [clip_fixed zero_le_one e,map_smul,hs_smul,norm_pow,norm_pow,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (by norm_num),survival]
  norm_num

lemma Track.finish (k : Track D s Y S c w) (p : 0 ≤ c)
    (j : 1 ≤ n) (i : (n:ℝ)*s = 1/2) (e : ∀ t, D.slide t S = S)
    (f : matHsNorm Y = 1) (g : 1 ≤ matHsNorm (Rows.rowMap D Y S)) :
    survival n ≤ 8*c+2*w := by
  obtain ⟨W,m,r⟩ := k
  let T := Rows.rowMap D Y
  apply (le_mul_of_one_le_right (survival_pos n).le g).trans
  rw [← clip_norm_fixed e s]
  rw [← sub_add_cancel (clip D s 1 (n+1) S) (clip D s 1 (n+1) W),
    ← clip_sub,map_add]
  apply (hs_add _ _).trans
  apply add_le_add
  · have u := m.neg
    rw [neg_sub] at u
    have a := u.point p zero_lt_one le_rfl n
    have b := u.mirror p zero_lt_one le_rfl j i
    apply (row_error _ _ f).trans
    simp only [inv_one,one_pow,mul_one] at a b
    linarith
  · have a := clip_point zero_lt_one le_rfl D s T W n
    simp only [inv_one,one_pow,mul_one] at a
    exact a.trans (mul_le_mul_of_nonneg_left r zero_le_two)
end Magnets.Wave
