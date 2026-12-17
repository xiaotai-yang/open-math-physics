import Magnets.Wave.Filter
import Gibbs.Quantum.Numerical

/-! # Bounds on all columns of a filtered product -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}

def Column (D : Energy μ) (s : ℝ) (A : Op μ) (b : ℝ) : Prop :=
  ∀ Z : Op μ, size D s (LinearMap.mulRight ℂ Z) A ≤ b*matHsNorm Z

lemma Column.of_norm (e : ‖A‖ ≤ b) : Column D s A b := by
  intro Z
  apply size_bound (mul_nonneg ((norm_nonneg _).trans e) (matHsNorm_nonneg _))
  intro t
  exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((D.rotate_norm _ _).trans e) (matHsNorm_nonneg _))

lemma Column.mono (h : Column D s A b) (e : b ≤ a) : Column D s A a :=
  fun Z => (h Z).trans (mul_le_mul_of_nonneg_right e (matHsNorm_nonneg _))

lemma Column.add (h : Column D s A a) (k : Column D s B b) : Column D s (A+B) (a+b) := by
  intro Z
  rw [add_mul]
  exact (size_add _ _ _ _ _).trans (add_le_add (h Z) (k Z))

lemma Column.neg (h : Column D s A a) : Column D s (-A) a := by
  intro Z
  rw [size_neg]
  exact h Z

lemma rotate_prod (D : Energy μ) (t : ℝ) (A B : Op μ) :
    D.rotate t (A*B) = D.rotate t A * D.rotate t B := by
  simpa only [rotate_adj,conjTranspose_conjTranspose] using D.rotate_mult t Aᴴ B

lemma Column.mul (k : Column D s B b) (h : ‖A‖ ≤ a) :
    Column D s (A*B) (a*b) := by
  intro Z
  have p := (norm_nonneg _).trans h
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (k Z) p)
  unfold size
  rw [← rms_scale p]
  apply rms_mono (orbit_good _ _ _ _) ((orbit_good _ _ _ _).scale _) (fun _ => matHsNorm_nonneg _)
  intro t
  simp only [orbit,LinearMap.mulRight_apply,rotate_prod,mul_assoc]
  exact (matHsNorm_mul_le_opNorm_mul_hsNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((D.rotate_norm _ _).trans h) (matHsNorm_nonneg _))

lemma Column.clip (h : Column D s A b) (p : 0 ≤ a) (n : ℕ) :
    Column D s (clip D s a n A) b := fun Z =>
  (clip_contract p _ _ _ _ _).trans (h Z)

lemma column_error (p : 0 ≤ a) (h : ‖D.slide s A‖ ≤ b) (k : ‖D.slide (-s) A‖ ≤ b)
    (n : ℕ) : Column D s (A-clip D s a n A) (n * (a * (b+b))) := by
  intro Z
  simp only [mul_assoc,add_mul]
  exact (clip_error p _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (Column.of_norm h Z)
      (Column.of_norm k Z)) p) (by positivity))

lemma norm_columns (p : 0 ≤ b) (h : ∀ Z : Op μ, matHsNorm (A*Z) ≤ b*matHsNorm Z) :
    ‖A‖ ≤ 2*b := by
  apply norm_of_tests p
  intro ρ
  rw [State.mean,← ρ.sqrt_square,mul_assoc,Matrix.trace_mul_comm, mul_assoc]
  apply (norm_trace_mul_le_hsNorm _ _).trans
  rw [lhs_root,one_mul]
  simpa only [lhs_root,mul_one] using h (ρ.eval sqrt)

variable {n : ℕ}
lemma Column.point (h : Column D s A b) (k : 0 ≤ b) (p : 0 < a) (q : a ≤ 1) (n : ℕ) :
    ‖Wave.clip D s a (n+1) A‖ ≤ 2*(2*a⁻¹^(n+1)*b) := by
  apply norm_columns (by positivity)
  intro Z
  rw [mul_assoc (2*_)]
  exact (clip_point p q D s (LinearMap.mulRight ℂ Z) A n).trans
    (mul_le_mul_of_nonneg_left (h Z) (by positivity))

lemma Column.mirror (h : Column D s A b) (k : 0 ≤ b) (p : 0 < a) (q : a ≤ 1)
    (j : 1 ≤ n) (e : (n:ℝ)*s = 1/2) :
    ‖D.slide (1/2) (Wave.clip D s a (n+1) A)‖ ≤ 2*(2*a⁻¹^(n+1)*b) := by
  apply norm_columns (by positivity)
  intro Z
  rw [mul_assoc (2*_)]
  exact (clip_mirror p q j e D (LinearMap.mulRight ℂ Z) A).trans
    (mul_le_mul_of_nonneg_left (h Z) (by positivity))

end Magnets.Wave
