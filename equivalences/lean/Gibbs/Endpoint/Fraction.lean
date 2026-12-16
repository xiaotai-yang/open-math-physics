import Gibbs.Endpoint.Schwarz

/-! # A fractional linear map sends the right half-plane to the disk -/
noncomputable section
open Real Filter Metric Set
open scoped Topology ComplexConjugate
namespace Gibbs.Endpoint
variable {z w p : ℂ} {x y a b c r : ℝ} {f : ℂ → ℂ}
open Complex (I)

def ratio (p z : ℂ) := (z-p)/(z+conj p)

lemma denominator (h : 0 < p.re) (j : 0 ≤ z.re) : z + conj p ≠ 0 := by
  have b : 0 < (z + conj p).re := by rw [Complex.add_re,Complex.conj_re];linarith
  exact fun e => by rw [e,Complex.zero_re] at b;exact lt_irrefl _ b

lemma ratio_le (h : 0 < p.re) (j : 0 ≤ z.re) : ‖ratio p z‖ ≤ 1 := by
  rw [ratio,norm_div]
  apply (div_le_one (norm_pos_iff.mpr (denominator h j))).mpr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
    Complex.normSq_sub,Complex.normSq_add,Complex.normSq_conj,
    starRingEnd_self_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.mul_re]
  linarith only [mul_nonneg j h.le]

lemma ratio_lower (h : 0 < p.re) (j : 0 ≤ z.re) (u : 0 ≤ r) (v : r ≤ 1)
    (k : ‖ratio p z‖ ≤ r) : p.re-z.re ≤ r*(z.re+p.re) := by
  rw [ratio,norm_div,div_le_iff₀ (norm_pos_iff.mpr (denominator h j))] at k
  have b := pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [mul_pow,←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.conj_re,
    Complex.conj_im,←sub_eq_add_neg] at b
  have t := mul_le_of_le_one_left (sq_nonneg (z.im-p.im)) (pow_le_one₀ u v (n := 2))
  apply le_of_sq_le_sq _ (mul_nonneg u (add_nonneg j h.le))
  rw [mul_pow]
  linarith only [b,t]

end Gibbs.Endpoint
