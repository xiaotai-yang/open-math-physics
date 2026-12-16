import Gibbs.Peierls.Magnet

/-!
# A zero approaching the real axis

After spin reversal the sine terms cancel exactly. The real part changes
sign on a field interval whose length tends to zero.
-/
noncomputable section
namespace Gibbs.Peierls
open Finset Real
variable {Ω : Type*} [Fintype Ω] {n : ℕ} {f : Ω → Spins n}

def energy (σ : Spins n) : ℝ := cost * (walls σ).card

def complexEnergy (t : ℝ) (σ : Spins n) : ℂ :=
  (energy σ:ℂ) - ((t * mag σ : ℝ) : ℂ) * Complex.I

lemma exp_real (σ : Spins n) (t : ℝ) :
    (Complex.exp (-(complexEnergy t σ))).re = weight σ * cos (t*mag σ) := by
  rw [weight_eq]
  simp [Complex.exp_re,complexEnergy,energy]

lemma exp_imag (σ : Spins n) (t : ℝ) :
    (Complex.exp (-(complexEnergy t σ))).im = weight σ * sin (t*mag σ) := by
  rw [weight_eq]
  simp [Complex.exp_im,complexEnergy,energy]

lemma FlipSymmetry.imag_zero (p : FlipSymmetry f) (t : ℝ) :
    (∑ ω, Complex.exp (-(complexEnergy t (f ω)))).im = 0 := by
  rw [Complex.im_sum]
  simp_rw [exp_imag]
  apply p.odd (fun σ => sin (t * mag σ))
  intro σ
  rw [mag_reverse,mul_neg,sin_neg]

lemma row_continuous (f : Ω → Spins n) :
    Continuous (fun t => raw f (fun σ => cos (t*mag σ))) := by
  unfold raw
  refine continuous_finset_sum _ fun ω _ => ?_
  exact continuous_const.mul (continuous_cos.comp (continuous_id.mul continuous_const))

theorem FlipSymmetry.has_zero (p : FlipSymmetry f) :
    ∃ t ∈ Set.Icc (0:ℝ) (field n), ∑ ω, Complex.exp (-(complexEnergy t (f ω))) = 0 := by
  have u : 0 ≤ raw f (fun σ => cos (0*mag σ)) := by
    simp only [raw,zero_mul,cos_zero,mul_one]
    exact sum_nonneg fun _ _ => (weight_pos _).le
  obtain ⟨t,b,e⟩ := intermediate_value_Icc' (field_pos n).le
    (row_continuous f).continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨p.phase_negative,u⟩)
  refine ⟨t,b,Complex.ext ?_ (p.imag_zero t)⟩
  rw [Complex.re_sum,Complex.zero_re]
  simp_rw [exp_real]
  exact e

end Gibbs.Peierls
