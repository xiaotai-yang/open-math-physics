import Gibbs.Synthesis.Gram

/-! # The continuum of frequencies realizes the same form -/
noncomputable section
open Real Finset MeasureTheory
open Matrix hiding vec
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Synthesis
open Alignment CkgGap Double Production Binning CKG
variable {μ κ ι ν ξ : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [Fintype ν] [DecidableEq ν] [Fintype ξ] [DecidableEq ξ]
  {a : ι → ℝ} {R : Op ι} {D : Energy μ} {P : Op μ} {V : ι → Op μ}

def coeffs (a : ι → ℝ) (u : ℝ) (i : ι) := (amplitude u (a i):ℂ)

def energy (a : ι → ℝ) (U W : ι → Op κ) (X : Op κ) (u : ℝ) :=
  (combine U (coeffs a u))ᴴ * X * combine W (coeffs a u)

omit [DecidableEq κ] in
lemma frequency (a : ι → ℝ) (U W : ι → Op κ) (X : Op κ) (u : ℝ) :
    energy a U W X u = ∑ i, ∑ j, (integrand (a i) (a j) u:ℂ) • ((U i)ᴴ * X * W j) := by
  rw [energy,expand]
  simp only [coeffs,Complex.star_def,Complex.conj_ofReal,integrand,Complex.ofReal_mul]

lemma finite (a : ι → ℝ) (U W : ι → Op κ) (X : Op κ) :
    Integrable (energy a U W X) := by
  rw [funext (frequency a U W X)]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (integrand_integrable (a i) (a j)).ofReal.smul_const _

lemma integral (a : ι → ℝ) (U W : ι → Op κ) (X : Op κ) :
    (∫ u, energy a U W X u) = form a U W X := by
  have c (i j : ι) : Integrable (fun u => (integrand (a i) (a j) u:ℂ) •
      ((U i)ᴴ * X * W j)) := ((integrand_integrable (a i) (a j)).ofReal (𝕜:=ℂ)).smul_const
    ((U i)ᴴ * X * W j)
  simp_rw [frequency]
  rw [integral_finset_sum univ (fun i _ => integrable_finset_sum univ (fun j _ => c i j)),form]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => c i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_smul_const,coeff]
  erw [integral_complex_ofReal]

end Gibbs.Synthesis
