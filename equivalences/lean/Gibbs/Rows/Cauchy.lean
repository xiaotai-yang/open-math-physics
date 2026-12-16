import Gibbs.Rows.TimeAverage

/-! # An integral estimate for the two Gaussian averages -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

lemma basic_cs {p q g h x : ℝ} (hg : 0 < g) (k : x^2 ≤ g*h) :
    2*p*q*x ≤ p^2*g + q^2*h := by
  apply le_of_mul_le_mul_left _ hg
  nlinarith only [sq_nonneg (p*g-q*x),mul_le_mul_of_nonneg_left k (sq_nonneg q)]

lemma integral_cs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {g h : ℝ → ℝ}
    (f₀ : Integrable f) (g₀ : Integrable g) (h₀ : Integrable h) (pg : ∀ x, 0 < g x)
    (k : ∀ x, ‖f x‖^2 ≤ g x*h x) :
    ‖∫ x, f x‖^2 ≤ (∫ x, g x)*(∫ x, h x) := by
  let p := ∫ x, ‖f x‖
  let q := ∫ x, g x
  have q₀ : 0 < q := (integral_pos_iff_support_of_nonneg (fun x => (pg x).le) g₀).mpr
    (by rw [show Function.support g = Set.univ by
              ext x
              exact iff_of_true (show g x ≠ 0 from (pg x).ne') (Set.mem_univ _)]
        simp)
  have t := integral_mono (f₀.norm.const_mul (2*p*q))
    ((g₀.const_mul (p^2)).add (h₀.const_mul (q^2)))
    (fun x => basic_cs (pg x) (k x))
  simp only [Pi.add_apply] at t
  rw [integral_const_mul,integral_add (g₀.const_mul _) (h₀.const_mul _),
    integral_const_mul,integral_const_mul] at t
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans
  apply le_of_mul_le_mul_left _ q₀
  change q*p^2 ≤ q*(q*_)
  change 2*p*q*p ≤ p^2*q+q^2*_ at t
  linarith only [t]

end Rows
end Gibbs
