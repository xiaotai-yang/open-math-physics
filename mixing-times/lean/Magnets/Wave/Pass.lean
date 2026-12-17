import Magnets.Wave.Contract

/-! # A two-sided step of the cutoff -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}


def pass (D : Energy μ) (s a : ℝ) (A : Op μ) := resolve D (-s) a (resolve D s a A)

lemma pass_sub (D : Energy μ) (s a : ℝ) (A B : Op μ) :
    pass D s a (A-B) = pass D s a A - pass D s a B := by
  rw [pass,resolve_sub,resolve_sub];rfl

lemma pass_slide (D : Energy μ) (s a t : ℝ) (A : Op μ) :
    pass D s a (D.slide t A) = D.slide t (pass D s a A) := by
  rw [pass,resolve_slide,resolve_slide];rfl

lemma pass_contract (p : 0 ≤ a) (D : Energy μ) (s : ℝ)
    (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (pass D s a A) ≤ size D s T A :=
  (contract p (Or.inr rfl) D T _).1.trans (contract p (Or.inl rfl) D T A).1

lemma pass_shift (p : 0 < a) (h : t = s ∨ t = -s)
    (D : Energy μ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (D.slide t (pass D s a A)) ≤ a⁻¹ * size D s T A := by
  rcases h with rfl|rfl
  · rw [pass,← resolve_slide]
    exact (contract p.le (Or.inr rfl) D T _).1.trans (shifted p (Or.inl rfl) D T _)
  · exact (shifted p (Or.inr rfl) D T _).trans
      (mul_le_mul_of_nonneg_left (contract p.le (Or.inl rfl) D T A).1 (by positivity))

def sides (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :=
  size D s T (D.slide s A) + size D s T (D.slide (-s) A)

lemma pass_error (p : 0 ≤ a) (D : Energy μ) (s : ℝ)
    (T : Op μ →ₗ[ℂ] Op μ) (A : Op μ) :
    size D s T (A-pass D s a A) ≤ a * sides D s T A := by
  have e : A-pass D s a A =
      resolve D (-s) a (A-resolve D s a A) + (A-resolve D (-s) a A) := by
    rw [pass,resolve_sub]; abel
  rw [e,sides,mul_add]
  exact (size_add _ _ _ _ _).trans (add_le_add
    ((contract p (Or.inr rfl) D T _).1.trans (discarded p (Or.inl rfl) D T A))
    (discarded p (Or.inr rfl) D T A))

lemma pass_fixed (p : 0 ≤ a) (e : ∀ t, D.slide t A = A)
    (s : ℝ) (z : ℂ) :
    pass D s a (z • A) = ((((1+a:ℝ):ℂ)⁻¹)^2 * z) • A := by
  rw [pass,resolve_smul,resolve_smul,resolve_fixed p (e s),resolve_smul,
    resolve_fixed p (e (-s)),smul_smul,smul_smul,_root_.sq]
  congr 1
  ring

end Magnets.Wave
