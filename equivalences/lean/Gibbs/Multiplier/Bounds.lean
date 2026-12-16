import Gibbs.Multiplier.Difference

/-! # Uniform scalar bounds on the two offset multipliers -/
noncomputable section
open Real Finset MeasureTheory
namespace Gibbs.Multiplier
open Ordered CKG
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t u v : ℝ}

lemma window_bound (u : ℝ) : ‖(u:ℂ)*window u‖ ≤ 4 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,window,Complex.norm_real,
    Real.norm_of_nonneg (by unfold sechWeight; positivity),sechWeight,←div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  rcases le_total 0 u with h|h
  · rw [abs_of_nonneg h]
    linarith [add_one_le_exp (u/4),exp_pos (-u/4)]
  · rw [abs_of_nonpos h]
    linarith [add_one_le_exp (-u/4),exp_pos (u/4)]

lemma anchor_bound (u : ℝ) : ‖anchor u‖ ≤ 3 := by
  suffices ∀ z : ℝ, 0 ≤ z → ‖anchor z‖ ≤ 3 by
    rcases le_total 0 u with h|h
    · exact this u h
    · rw [←even]
      exact this _ (neg_nonneg.mpr h)
  intro z h
  rw [anchor,fermi,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_inv,
    ←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg
      (add_nonneg (by positivity) (log_nonneg (by linarith [exp_pos (-z)])))]
  have b : z*(1+exp (z/2))⁻¹ ≤ 2 := by
    rw [←div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [add_one_le_exp (z/2)]
  linarith [log_le_sub_one_of_pos (show 0 < 1+exp (-z) by positivity),
    exp_le_one_iff.mpr (neg_nonpos.mpr h)]

lemma diagonal (g f : ι → ℂ) (h : ∀ i, ‖g i‖ ≤ C) (p : 0 ≤ C) :
    ‖cart (fun i => g i * f i)‖ ≤ C * ‖cart f‖ := by
  have e : C = ‖(C:ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg p]
  rw [e,←norm_smul,←cart_mul]
  apply cart_mono
  intro i
  rw [norm_mul,norm_mul,←e]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

end Gibbs.Multiplier
