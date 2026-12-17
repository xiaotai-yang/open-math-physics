import Magnets.Wave.Resolver

/-! # Both the retained and the discarded pieces are contractions -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}


lemma cross_positive (D : Energy μ) (h : t = s ∨ t = -s) :
    Positive (fun i j => window (freq D s) i j *
      (exp (t*D.freq i)+exp (t*D.freq j))) := by
  have e (i) : freq D s i / 4 = s*D.freq i := by rw [freq]; ring
  have b (i) : -freq D s i / 4 = -s*D.freq i := by rw [neg_div,e,neg_mul]
  rcases h with rfl|rfl
  · simpa only [e,window] using plus_kernel (freq D t)
  · simpa only [b,window] using minus_kernel (freq D s)

lemma contract (p : 0 ≤ a) (h : t = s ∨ t = -s)
    (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (resolve D t a A) ≤ size D s T A ∧
      size D s T (A - resolve D t a A) ≤ size D s T A := by
  have f := contraction _ _ (amplitudes D T (resolve D t a A)) p (cross_positive D h)
  have g (i) : amplitudes D T (A-resolve D t a A) i =
      ((a*exp (t*D.freq i):ℝ):ℂ) • amplitudes D T (resolve D t a A) i := by
    have q : coeff D (A-resolve D t a A) i =
        ((a*exp (t*D.freq i):ℝ):ℂ) * coeff D (resolve D t a A) i := by
      have r (Y Z : Op μ) : coeff D (Y-Z) i = coeff D Y i - coeff D Z i := by
        simp [Ordered.coeff]
      rw [r,resolve_eq p D t A,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul,
        add_sub_cancel_left]
    rw [amplitudes,amplitudes,← map_smul,piece_scale q]
  constructor
  · apply le_of_sq_le_sq _ (size_pos _ _ _ _)
    rw [size_square,size_square,funext (resolve_amp p D t T A)]
    exact f.1
  · apply le_of_sq_le_sq _ (size_pos _ _ _ _)
    rw [size_square,size_square,funext g,funext (resolve_amp p D t T A)]
    exact f.2

lemma discarded (p : 0 ≤ a) (h : t = s ∨ t = -s)
    (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (A - resolve D t a A) ≤ a * size D s T (D.slide t A) := by
  rw [resolve_diff p,size_smul,Complex.norm_real,Real.norm_of_nonneg p,
    ← resolve_slide]
  exact mul_le_mul_of_nonneg_left (contract p h _ _ _).1 p

lemma shifted (p : 0 < a) (h : t = s ∨ t = -s)
    (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (D.slide t (resolve D t a A)) ≤ a⁻¹ * size D s T A := by
  have q := (contract p.le h D T A).2
  rw [resolve_diff p.le,size_smul,Complex.norm_real,Real.norm_of_nonneg p.le] at q
  exact (le_inv_mul_iff₀ p).mpr q

end Magnets.Wave
