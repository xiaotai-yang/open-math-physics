import Gibbs.Parent.Seed

/-! # Norm comparisons through absolutely integrable operators -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs
open CKG CkgGap Double Rows
namespace Parent

variable {x y s t u v ν ω C c K b : ℝ}
variable {μ ι κ : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {D : Energy μ} {A B Y P : Op μ} {H : Energy κ} {F : Op μ →⋆ₐ[ℂ] Op κ}
variable {Q : Op κ} {r : ℝ}
open Alignment

lemma compare_integrals (F : Op μ →⋆ₐ[ℂ] Op κ) {f : ℝ → Op μ}
    {g : ℝ → Op κ} {w : ℝ → ℝ} (f₀ : Integrable f) (g₀ : Integrable g)
    (w₀ : Integrable w) (k : ∀ x, ‖F (f x)-g x‖ ≤ C * w x) :
    ‖F (∫ x, f x) - ∫ x, g x‖ ≤ C * ∫ x, w x := by
  let L : Op μ →L[ℂ] Op κ := LinearMap.toContinuousLinearMap F.toLinearMap
  change ‖L (∫ x, f x) - ∫ x, g x‖ ≤ _
  rw [←L.integral_comp_comm f₀,←integral_sub (L.integrable_comp f₀) g₀,←integral_const_mul]
  exact norm_integral_le_of_norm_le (w₀.const_mul _) (ae_of_all _ k)

def gauss (s : ℝ) := (√(π/2))⁻¹ * exp 1 * exp (-1*s^2)
def multiplier := base * ∫ s, gauss s

lemma gauss_nonneg (s : ℝ) : 0 ≤ gauss s := by unfold gauss; positivity

lemma gauss_int : Integrable gauss :=
  (integrable_exp_neg_mul_sq zero_lt_one).const_mul _

lemma multiplier_pos : 0 < multiplier := by
  unfold multiplier gauss
  rw [integral_const_mul,integral_gaussian]
  have z := base_pos
  positivity

lemma weight_gauss (s t : ℝ) :
    CKG.density s * exp |t+sqrt 2*s| ≤ exp |t| * gauss s := by
  have a := abs_add_le t (sqrt 2*s)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at a
  have b : sqrt 2 * |s| ≤ 2 * |s| :=
    mul_le_mul_of_nonneg_right (by norm_num [sqrt_le_iff]) (abs_nonneg _)
  rw [CKG.density,gauss,mul_assoc,←exp_add,
    mul_assoc (√(π/2))⁻¹,←exp_add,mul_left_comm (exp |t|),←exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  nlinarith [sq_nonneg (|s|-1),sq_abs s]

def Orbit (F : Op μ →⋆ₐ[ℂ] Op κ) (D : Energy μ) (P : Op μ) (H : Energy κ)
    (Q : Op κ) (b : ℝ) := ∀ t, ‖F (D.rotate t P)-H.rotate t Q‖ ≤ b * exp |t|

end Parent
end Gibbs
