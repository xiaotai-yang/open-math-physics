import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two consequences of a gap for an arbitrary positive Hermitian form

The ambient space can already carry another norm. Only these calculations
use the auxiliary norm associated with the form.
-/
noncomputable section
open Finset Real
open scoped InnerProductSpace ComplexConjugate
namespace Gibbs.Spectral
section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V)
  {M : V →ₗ[ℂ] V} {a : Fin n → ℝ}

lemma expansion (h : ∀ i, M (b i) = (a i:ℂ) • b i) (x y : V) :
    ⟪x,M y⟫_ℂ = ∑ i, (a i:ℂ) * (⟪x,b i⟫_ℂ * ⟪b i,y⟫_ℂ) := by
  have q := congrArg (fun v => ⟪x,M v⟫_ℂ) (b.sum_repr y)
  dsimp only at q
  rw [← q,map_sum,inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,h,inner_smul_right,inner_smul_right,b.repr_apply_apply]
  ring

lemma low {γ : ℝ} (h : ∀ i, M (b i) = (a i:ℂ) • b i) (s : ∀ i, γ ≤ a i) (x : V) :
    γ * (⟪x,x⟫_ℂ).re ≤ (⟪x,M x⟫_ℂ).re := by
  have k : (⟪x,x⟫_ℂ).re = ‖x‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  rw [k, ← b.sum_sq_norm_inner_right, mul_sum, expansion b h, Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← inner_conj_symm x (b i),Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (s i) (sq_nonneg _)

lemma high {C : ℝ} (h : ∀ i, M (b i) = (a i:ℂ) • b i)
    (s : ∀ i, |a i| ≤ C) (c : 0 ≤ C) (x y : V) :
    ‖⟪x,M y⟫_ℂ‖ ≤ C * (‖x‖ * ‖y‖) := by
  rw [expansion b h]
  have k := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖⟪x,b i⟫_ℂ‖) (fun i => ‖⟪b i,y⟫_ℂ‖)
  rw [b.sum_sq_norm_inner_left,b.sum_sq_norm_inner_right,sqrt_sq (norm_nonneg _),
    sqrt_sq (norm_nonneg _)] at k
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left k c))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (s i) (by positivity)

end
end Gibbs.Spectral
