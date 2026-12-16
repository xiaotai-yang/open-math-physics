import Gibbs.Fourier.ColumnBound

/-!
# A finite-sum form of Parseval's identity

The dimension-free bound on a filtered pair now follows directly from
bounds on unfiltered real-time orbits. We need no integrability estimate
in frequency for the individual operator norms.
-/
noncomputable section
open Matrix Finset MeasureTheory Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG.Modes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma signal_square (X : Modes ι) (t : ℝ) :
    (density t : ℂ) • ((X.signal t)ᴴ * X.signal t) =
      ∑ i, ∑ j, ((density t : ℂ) * phase (X.ν j - X.ν i) t) • ((X.part i)ᴴ * X.part j) := by
  rw [signal, conjTranspose_sum, Matrix.sum_mul, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [phase_sub, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_assoc, mul_comm (phase (X.ν j) t)]

theorem parseval (X : Modes ι) :
    pair overlap X X 1 = ∫ t, (density t : ℂ) • ((X.signal t)ᴴ * X.signal t) := by
  let f := fun i j t => ((density t : ℂ) * phase (X.ν j - X.ν i) t) •
    ((X.part i)ᴴ * X.part j)
  have a (i j) : Integrable (f i j) := (phase_integrable _).smul_const _
  have b (i) : Integrable (fun t => ∑ j, f i j t) := integrable_finset_sum _ (fun j _ => a i j)
  simp_rw [signal_square]
  change pair overlap X X 1 = ∫ t, ∑ i, ∑ j, f i j t
  rw [integral_finset_sum _ (fun i _ => b i), pair]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => a i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [mul_one]
  erw [integral_smul_const, gaussian_identity]

lemma diagonal_bound (X : Modes ι) (g : ℝ → ℝ) (hg : Integrable g)
    (p : ∀ t, density t * ‖X.signal t‖^2 ≤ g t) : ‖pair overlap X X 1‖ ≤ ∫ t, g t := by
  rw [parseval]
  apply norm_integral_le_of_norm_le hg
  apply ae_of_all
  intro t
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (density_pos _).le,
    l2_opNorm_conjTranspose_mul_self, ← sq]
  exact p t

lemma bounded_diagonal (X : Modes ι) {B : ℝ} (p : ∀ t, ‖X.signal t‖ ≤ B) :
    ‖pair overlap X X 1‖ ≤ B^2 := by
  have h := X.diagonal_bound _ (density_integrable.mul_const (B^2)) fun t =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (p t) 2) (density_pos _).le
  rwa [integral_mul_const, density_mass, one_mul] at h

def moment (v : ℝ) := (√(π/2))⁻¹ * exp (v^2) * √π

lemma moment_pos (v : ℝ) : 0 < moment v := by unfold moment; positivity

lemma growth_diagonal (X : Modes ι) {B v : ℝ} (p : ∀ t, ‖X.signal t‖ ≤ B * exp (v * |t|)) :
    ‖pair overlap X X 1‖ ≤ B^2 * moment v := by
  let C := B^2 * ((√(π/2))⁻¹ * exp (v^2))
  apply le_trans (X.diagonal_bound _ ((integrable_exp_neg_mul_sq zero_lt_one).const_mul C) ?_)
  · rw [integral_const_mul, integral_gaussian, div_one, moment, ← mul_assoc (B^2)]
  intro t
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (p t) 2) (density_pos _).le).trans
  rw [mul_pow, density, ← exp_nat_mul]
  change _ ≤ C * exp (-1*t^2)
  unfold C
  rw [show (√(π/2))⁻¹ * exp (-2*t^2) * (B^2 * exp ((2:ℕ)*(v*|t|))) =
      B^2 * (√(π/2))⁻¹ * (exp (-2*t^2) * exp ((2:ℕ)*(v*|t|))) by ring,
    ← mul_assoc (B^2), mul_assoc (B^2 * _), ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  push_cast
  nlinarith [sq_nonneg (|t|-v), sq_abs t]

end Gibbs.CKG.Modes
