import Gibbs.Rows.Bell

/-! # A scaled Cauchy–Schwarz inequality and a Gaussian average -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

lemma scaled_cs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g h : ℝ → ℝ} {A B : ℝ}
    (f₀ : Integrable f) (g₀ : Integrable g) (h₀ : Integrable h) (pg : ∀ x, 0 < g x)
    (p : 0 < A) (k : ∀ x, A*‖f x‖^2 ≤ B * g x * h x) :
    A*‖∫ x, f x‖^2 ≤ B*(∫ x, g x)*(∫ x, h x) := by
  have v (x : ℝ) : ‖f x‖^2 ≤ g x * (B/A * h x) := by
    rw [div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀' p,←mul_assoc (g x),mul_comm (g x) B]
    exact k x
  have w := integral_cs f₀ g₀ (h₀.const_mul (B/A)) pg v
  rw [integral_const_mul,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀' p] at w
  exact w.trans_eq (by ring)

def window (u : ℝ) (F : ℝ → ℝ) := ∫ v, bell (v-u)*F v

lemma window_finite {F : ℝ → ℝ} (h : Integrable F) (u : ℝ) :
    Integrable (fun v => bell (v-u)*F v) := by
  apply h.norm.mono' ((show Continuous (fun v => bell (v-u)) by unfold bell;fun_prop).aestronglyMeasurable.mul
    h.aestronglyMeasurable)
  apply ae_of_all
  intro x
  dsimp only [Pi.mul_apply]
  rw [norm_mul,Real.norm_of_nonneg (bell_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (bell_small _)

lemma window_le {F : ℝ → ℝ} (h : Integrable F) (n : ∀ x, 0 ≤ F x) (u : ℝ) :
    window u F ≤ ∫ v, F v :=
  integral_mono (window_finite h u) h fun x => mul_le_of_le_one_left (n x) (bell_small _)

end Rows
end Gibbs
