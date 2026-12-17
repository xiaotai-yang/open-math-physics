import Magnets.Wave.Evaluation

/-! # A rational cutoff as the inverse of one small imaginary-time shift -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}


def resolve (D : Energy μ) (t a : ℝ) (A : Op μ) :=
  D.fromBasis (Matrix.of fun i j => ((1+a*exp (t*D.freq (i,j)) : ℝ):ℂ)⁻¹ *
    D.toBasis A i j)

lemma entry (D : Energy μ) (t a : ℝ) (A : Op μ) (i : μ × μ) :
    coeff D (resolve D t a A) i =
      ((1+a*exp (t*D.freq i) : ℝ):ℂ)⁻¹ * coeff D A i := by
  simp [resolve,Ordered.coeff]

lemma lift_eq {A B : Op μ} (e : ∀ i, coeff D A i = coeff D B i) : A = B := by
  apply D.toBasis_injective
  ext i j : 1
  exact e (i,j)

lemma resolve_sub (D : Energy μ) (t a : ℝ) (A B : Op μ) :
    resolve D t a (A-B) = resolve D t a A - resolve D t a B := by
  apply lift_eq (D := D)
  intro i
  have u (P Q : Op μ) : coeff D (P-Q) i = coeff D P i - coeff D Q i := by
    simp [Ordered.coeff]
  rw [u,entry,entry,entry,u,mul_sub]

lemma resolve_smul (D : Energy μ) (t a : ℝ) (z : ℂ) (A : Op μ) :
    resolve D t a (z • A) = z • resolve D t a A := by
  apply lift_eq (D := D)
  intro i
  have u (P : Op μ) : coeff D (z • P) i = z * coeff D P i := by
    simp [Ordered.coeff]
  rw [u,entry,entry,u,mul_left_comm]

lemma resolve_slide (D : Energy μ) (t a b : ℝ) (A : Op μ) :
    resolve D t a (D.slide b A) = D.slide b (resolve D t a A) := by
  apply lift_eq (D := D)
  intro i
  rw [entry,diag_shift,diag_shift,entry,mul_left_comm]

lemma resolve_eq (p : 0 ≤ a) (D : Energy μ) (t : ℝ) (A : Op μ) (i : μ × μ) :
    coeff D A i = ((1+a*exp (t*D.freq i) : ℝ):ℂ) * coeff D (resolve D t a A) i := by
  rw [entry,mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma resolve_diff (p : 0 ≤ a) (D : Energy μ) (t : ℝ) (A : Op μ) :
    A - resolve D t a A = (a:ℂ) • D.slide t (resolve D t a A) := by
  apply lift_eq (D := D)
  intro i
  have u (P Q : Op μ) : coeff D (P-Q) i = coeff D P i - coeff D Q i := by
    simp [Ordered.coeff]
  have v (P : Op μ) : coeff D ((a:ℂ) • P) i = (a:ℂ) * coeff D P i := by
    rw [Ordered.coeff,D.toBasis_smul,Matrix.smul_apply]; rfl
  rw [u,v,diag_shift,resolve_eq p D t A,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_mul]
  ring

lemma resolve_fixed (p : 0 ≤ a) (h : D.slide t A = A) :
    resolve D t a A = ((1+a:ℝ):ℂ)⁻¹ • A := by
  have q := resolve_diff p D t A
  rw [← resolve_slide,h] at q
  have z : ((1+a:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [eq_inv_smul_iff₀ z,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,← q]
  abel

lemma resolve_amp (p : 0 ≤ a) (D : Energy μ) (t : ℝ)
    (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) (i : μ × μ) :
    amplitudes D T A i =
      ((1+a*exp (t*D.freq i) : ℝ):ℂ) • amplitudes D T (resolve D t a A) i := by
  rw [amplitudes,amplitudes,← map_smul,piece_scale (resolve_eq p D t A i)]

end Magnets.Wave
