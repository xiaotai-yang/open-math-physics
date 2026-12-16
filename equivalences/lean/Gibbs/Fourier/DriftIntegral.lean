import Gibbs.Fourier.Beta

/-!
# A bounded integral for the exact CKG loss

The two lists use the same real time and opposite frequency shifts.
The positive majorant also absorbs one exponential moment of that time.
-/
noncomputable section
open Matrix Finset MeasureTheory Set Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

def onUnit : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
def envelope (x : ℝ) := weight x * exp (clock x) + weight x * exp (-clock x)

lemma tilt_norm (a b x : ℝ) : ‖tilt a b x‖ = weight x * exp (a * clock x) := by
  rw [tilt, norm_mul, norm_mul, phase_norm, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (weight_pos _).le, Real.norm_of_nonneg (exp_pos _).le]

lemma tilt_finite {a : ℝ} (ha : |a| ≤ 1) :
    Integrable (fun x => weight x * exp (a * clock x)) onUnit := by
  have h : Integrable (tilt a 0) onUnit := tilt_integrable ha 0
  simpa only [tilt_norm] using h.norm

lemma envelope_finite : Integrable envelope onUnit := by
  have p := (tilt_finite (a := 1) (by norm_num)).add
    (tilt_finite (a := -1) (by norm_num))
  simpa only [one_mul, neg_mul, Pi.add_def, envelope] using p

lemma envelope_bound (x : ℝ) : weight x * exp |clock x| ≤ envelope x := by
  unfold envelope
  have := weight_pos x
  rcases le_total 0 (clock x) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonpos h]
    exact le_add_of_nonneg_left (by positivity)

lemma envelope_nonneg (x : ℝ) : 0 ≤ envelope x :=
  (mul_nonneg (weight_pos x).le (exp_nonneg _)).trans (envelope_bound x)

namespace Modes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def integrandLoss (X : Modes ι) (x : ℝ) :=
  ((exp (1/8)*weight x : ℝ) : ℂ) •
    pair coeff (X.shifted (-1/2) (clock x)) (X.shifted (1/2) (clock x)) 1

def integrandEntry (ν μ x : ℝ) : ℂ :=
  tilt 0 (μ-ν) x * ((exp (1/8) * coeff (ν+(-1/2)) (μ+1/2) : ℝ) : ℂ)

lemma entry_finite (ν μ : ℝ) : Integrable (integrandEntry ν μ) onUnit :=
  (show Integrable (tilt 0 (μ-ν)) onUnit from tilt_integrable (by norm_num) _).mul_const _

lemma entry_eval (ν μ : ℝ) : (∫ x, integrandEntry ν μ x ∂onUnit) = lossCoeff ν μ := by
  unfold integrandEntry onUnit
  erw [integral_mul_const, integral_tilt, lossCoeff, Complex.ofReal_mul _ (sechWeight _), mul_comm]

lemma integrand_form (X : Modes ι) (x : ℝ) :
    X.integrandLoss x = form (fun ν μ => integrandEntry ν μ x) X X 1 := by
  rw [integrandLoss, shifted_form, form, form, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  simp only [integrandEntry, tilt, zero_mul, exp_zero, Complex.ofReal_one, one_mul,
    Complex.ofReal_mul]
  ring

theorem loss_integral (X : Modes ι) :
    Integrable X.integrandLoss onUnit ∧
    (∫ x, X.integrandLoss x ∂onUnit) = X.loss := by
  let f := fun i j x => integrandEntry (X.ν i) (X.ν j) x •
    ((X.part i)ᴴ * (1:Op ι) * X.part j)
  have a (i j) : Integrable (f i j) onUnit := (entry_finite _ _).smul_const _
  have b (i) : Integrable (fun x => ∑ j, f i j x) onUnit :=
    integrable_finset_sum _ (fun j _ => a i j)
  have eq : X.integrandLoss = fun x => ∑ i, ∑ j, f i j x := funext X.integrand_form
  rw [eq]
  refine ⟨integrable_finset_sum _ (fun i _ => b i),?_⟩
  rw [integral_finset_sum _ (fun i _ => b i), loss, form]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => a i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  erw [integral_smul_const, entry_eval]

end Modes
end Gibbs.CKG
