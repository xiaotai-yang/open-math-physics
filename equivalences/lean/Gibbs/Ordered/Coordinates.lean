import Gibbs.Fourier.Logistic

/-! # Euclidean estimates on finite lists of matrix coefficients -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

abbrev E (ι : Type) := EuclideanSpace ℂ ι

def cart (u : ι → ℂ) : E ι := WithLp.toLp _ u

omit [Fintype ι] in
lemma cart_apply (u : ι → ℂ) (i : ι) : cart u i = u i := rfl

lemma cart_add (u v : ι → ℂ) : cart (fun i => u i + v i) = cart u + cart v := rfl
lemma cart_sub (u v : ι → ℂ) : cart (fun i => u i - v i) = cart u - cart v := rfl
omit [Fintype ι] in
lemma cart_mul (z : ℂ) (u : ι → ℂ) : cart (fun i => z*u i) = z • cart u := rfl

lemma cart_sq (u : ι → ℂ) : ‖cart u‖^2 = ∑ i, ‖u i‖^2 :=
  EuclideanSpace.norm_sq_eq _

lemma cart_mono {u v : ι → ℂ} (h : ∀ i, ‖u i‖ ≤ ‖v i‖) :
    ‖cart u‖ ≤ ‖cart v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cart_sq,cart_sq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _

lemma cart_eq {u v : ι → ℂ} (h : ∀ i, ‖u i‖ = ‖v i‖) :
    ‖cart u‖ = ‖cart v‖ :=
  le_antisymm (cart_mono fun i => (h i).le) (cart_mono fun i => (h i).ge)

lemma cart_expand [DecidableEq ι] (u : ι → ℂ) :
    cart u = ∑ i : ι, u i • EuclideanSpace.single i (1:ℂ) := by
  ext i
  let p := PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => ℂ) i
  change u i = p _
  rw [map_sum]
  simp [p]

lemma cart_deriv {u : ℝ → ι → ℂ} {v : ι → ℂ}
    (h : ∀ i, HasDerivAt (fun t => u t i) (v i) t) :
    HasDerivAt (fun t => cart (u t)) (cart v) t := by
  classical
  simp only [cart_expand]
  exact HasDerivAt.fun_sum fun i _ => @HasDerivAt.smul_const ℝ _ (E ι) _ _ t ℂ _ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ _) _ _ (h i) (EuclideanSpace.single i 1)

lemma cart_integral {m : Measure ℝ} {u : ℝ → ι → ℂ}
    (h : ∀ i, Integrable (fun t => u t i) m) :
    (∫ t, cart (u t) ∂m) = cart (fun i => ∫ t, u t i ∂m) := by
  classical
  simp only [cart_expand]
  rw [integral_finset_sum _ (fun i _ => (h i).smul_const _)]
  simp only [integral_smul_const]
  rfl

end Ordered
end Gibbs
