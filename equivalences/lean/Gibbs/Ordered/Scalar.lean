import Gibbs.Ordered.Fermi

/-! # The two identities for a single ordered pair of frequencies -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

def stretch (u : ℝ) := (exp (u/2):ℂ)
def left (u : ℝ) (a b : ℂ) := a-stretch u*b
def right (u : ℝ) (a b : ℂ) := stretch u*a-b
def modified (u : ℝ) (a b : ℂ) := a-fermi u*left u a b

lemma factor_ne (u : ℝ) : 1 + stretch u ≠ 0 := by
  rw [stretch,←Complex.ofReal_one,←Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

lemma scalar_sum (u : ℝ) (a b : ℂ) :
    a-b = fermi u*left u a b + fermi u*right u a b := by
  have y := factor_ne u
  change _ = (1+stretch u)⁻¹ * (a-stretch u*b) + (1+stretch u)⁻¹ * (stretch u*a-b)
  field_simp
  ring

lemma multiplied (u : ℝ) (a b : ℂ) :
    ((2*sinh (u/2):ℝ):ℂ) * modified u a b = right u a b - left u a b := by
  have y := factor_ne u
  have e : stretch u ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have h : ((2*sinh (u/2):ℝ):ℂ) = stretch u - (stretch u)⁻¹ := by
    rw [sinh_eq,exp_neg,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Complex.ofReal_sub,Complex.ofReal_inv]
    rfl
  rw [h]
  change _ * (a-(1+stretch u)⁻¹ * (a-stretch u*b)) = (stretch u*a-b) - (a-stretch u*b)
  field_simp
  ring

lemma scalar_diff (u : ℝ) (a b : ℂ) :
    (u:ℂ) * modified u a b = smooth u * (right u a b-left u a b) := by
  rw [←multiplied,←mul_assoc,smooth,logistic_multiplier]

end Ordered
end Gibbs
