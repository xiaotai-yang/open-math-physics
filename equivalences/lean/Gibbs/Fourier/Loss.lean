import Gibbs.Fourier.Spectrum

/-!
# Rewriting the exact drift without energy-dependent denominators

The factor exp((ν−μ)/4) is absorbed by opposite half-unit translations
of the two Gaussian amplitudes. The remaining multiplier is a hyperbolic
secant of their frequency difference.
-/
noncomputable section
open Matrix Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs.CKG

def sechWeight (v : ℝ) := (exp (v/4) + exp (-v/4))⁻¹

def lossCoeff (ν μ : ℝ) : ℂ :=
  (exp (1/8) * coeff (ν+(-1/2)) (μ+1/2) * sechWeight (μ-ν) : ℝ)

lemma shift_product (ν μ u : ℝ) :
    exp (1/8) * integrand (ν+(-1/2)) (μ+1/2) u =
      exp ((ν-μ)/4) * integrand ν μ u := by
  unfold integrand amplitude
  rw [mul_mul_mul_comm _ (exp _) _ (exp _), mul_mul_mul_comm _ (exp _) _ (exp _),
    mul_left_comm (exp (1/8)), mul_left_comm (exp ((ν-μ)/4))]
  congr 1
  simp only [← exp_add]
  congr 1
  ring

lemma shift_coeff (ν μ : ℝ) : exp (1/8) * coeff (ν+(-1/2)) (μ+1/2) =
    exp ((ν-μ)/4) * coeff ν μ := by
  rw [coeff, coeff, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (shift_product ν μ))

lemma shift_ratio (a b c : ℝ) :
    exp ((a-b-(a-c))/4) * sechWeight (a-c-(a-b)) =
      exp (-b/2) / (exp (-b/2) + exp (-c/2)) := by
  let q := exp ((b+c)/4)
  have e : exp ((a-b-(a-c))/4) = q * exp (-b/2) := by
    unfold q
    rw [← exp_add]
    congr 1
    ring
  have p : exp ((a-c-(a-b))/4) = q * exp (-c/2) := by
    unfold q
    rw [← exp_add]
    congr 1
    ring
  have h : exp (-(a-c-(a-b))/4) = q * exp (-b/2) := by
    rw [← e]
    congr 1
    ring
  rw [sechWeight, p, h, e, ← div_eq_mul_inv, add_comm (q * _), ← mul_add,
    mul_div_mul_left _ _ (exp_pos _).ne']

lemma loss_coeff_energy (a b c : ℝ) : lossCoeff (a-b) (a-c) =
    (coeff (a-b) (a-c) : ℂ) *
      ((exp (-b/2) : ℂ) / ((exp (-b/2) : ℂ) + (exp (-c/2) : ℂ))) := by
  rw [lossCoeff, shift_coeff, mul_comm (exp _), mul_assoc, shift_ratio]
  push_cast
  rfl

namespace Modes
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def loss (X : Modes ι) := form lossCoeff X X 1

def action (X : Modes ι) (A : Op ι) := pair coeff X X A - X.lossᴴ * A - A * X.loss

lemma loss_embed (X : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) : (X.embed f).loss = f X.loss := by
  have h := form_embed lossCoeff X X f 1
  rw [map_one] at h
  exact h

lemma action_embed (X : Modes ι) (f : Op ι →⋆ₐ[ℂ] Op κ) (A : Op ι) :
    (X.embed f).action (f A) = f (X.action A) := by
  rw [action, action, pair_embed, loss_embed, map_sub, map_sub, map_mul, map_mul, embed_star]

end Modes

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma modes_loss (D : Energy ι) (P : Op ι) :
    D.toBasis (D.modes P).loss = drift D.E (D.toBasis P) := by
  have m : mass D.E (D.toBasis P) =
      D.toBasis (Modes.pair coeff (D.modes P) (D.modes P) 1) := by
    rw [D.modes_gain, Energy.toBasis_one, mass]
  ext j l : 1
  rw [Modes.loss, D.modes_identity, drift_apply, m, Modes.pair_form, D.modes_identity,
    Finset.sum_mul, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [loss_coeff_energy, w, w]
  ring

theorem single_modes (D : Energy ι) (P A : Op ι) :
    single D P A = (D.modes P).action A := by
  apply D.toBasis_injective
  simp only [single_basis, seed_apply, Modes.action, Energy.toBasis_sub, Energy.toBasis_mul,
    Energy.toBasis_star, modes_loss, Energy.modes_gain]

end Gibbs.CKG
