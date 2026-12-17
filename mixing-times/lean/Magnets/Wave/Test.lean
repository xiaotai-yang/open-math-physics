import Magnets.Wave.Orbit

/-! # Recovering an unsmeared matrix from its two small shifts -/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}
variable [DecidableEq μ] {D : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}
  {A B Y Z : Op μ}


def sampleCoef (x : ℝ) (z : ℂ) (t : ℝ) :=
  weight t * (phase x t * z).re

lemma average_coef (x : ℝ) (z : ℂ) :
    Integrable (sampleCoef x z) ∧ (∫ t, sampleCoef x z t) = kernel x * z.re := by
  have i := (Rows.density_int x).mul_const z
  have k := integral_re i
  change (∫ t, (((Rows.density t:ℂ)*phase x t)*z).re) =
    (∫ t, ((Rows.density t:ℂ)*phase x t)*z).re at k
  have e : sampleCoef x z = fun t => 2 * (((Rows.density t:ℂ)*phase x t)*z).re := by
    funext t
    rw [sampleCoef,weight,mul_assoc (Rows.density t:ℂ),Rows.real_part,mul_assoc]
  rw [e]
  refine ⟨i.re.const_mul _,?_⟩
  rw [integral_const_mul,k]
  erw [integral_mul_const z (fun t => (Rows.density t:ℂ)*phase x t),Rows.transform]
  rw [Rows.real_part,kernel,mul_assoc]

def measureAt (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ)
    (A B : Op μ) (t : ℝ) :=
  weight t * (Rows.pairing B (T (D.rotate (4*s*t) A))).re

lemma measureAt_integral (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A B : Op μ) :
    Integrable (measureAt D s T A B) ∧ (∫ t, measureAt D s T A B t) =
      ∑ i, kernel (freq D s i) * (Rows.pairing B (amplitudes D T A i)).re := by
  let z := fun i => Rows.pairing B (amplitudes D T A i)
  have e : measureAt D s T A B = fun t => ∑ i, sampleCoef (freq D s i) (z i) t := by
    funext t
    simp only [measureAt,components,Rows.pairing,Matrix.mul_smul,
      trace_sum,trace_smul,smul_eq_mul,Complex.re_sum,Finset.mul_sum,sampleCoef,z]
  have h (i) := (average_coef (freq D s i) (z i)).1
  rw [e]
  refine ⟨integrable_finset_sum _ fun i _ => h i,?_⟩
  rw [integral_finset_sum _ (fun i _ => h i)]
  exact sum_congr rfl fun i _ => (average_coef _ _).2

lemma piece_scale {i : μ × μ} {z : ℂ} (e : coeff D B i = z * coeff D A i) :
    D.piece i B = z • D.piece i A := by
  apply D.toBasis_injective
  ext j k : 1
  rw [D.toBasis_smul,Matrix.smul_apply,D.piece_coord,D.piece_coord]
  split
  · next p => subst i;exact e
  · simp

lemma shifts (D : Energy μ) (s : ℝ) (A : Op μ) (i : μ × μ) :
    D.piece i (D.slide s A + D.slide (-s) A) =
      ((exp (s*D.freq i) + exp (-s*D.freq i) : ℝ):ℂ) • D.piece i A := by
  apply piece_scale
  rw [Complex.ofReal_add,add_mul,← diag_shift,← diag_shift]
  simp [coeff]

lemma kernel_shifts (s x : ℝ) : kernel (4*s*x) * (exp (s*x) + exp (-s*x)) = 2 := by
  rw [kernel,CKG.sechWeight,show 4*s*x/4=s*x by ring,
    show -(4*s*x)/4 = -s*x by ring,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

lemma average_shift (D : Energy μ) (s : ℝ) (T : Op μ →ₗ[ℂ] Op μ) (A B : Op μ) :
    (∫ t, measureAt D s T (D.slide s A + D.slide (-s) A) B t) =
      2 * (Rows.pairing B (T A)).re := by
  rw [(measureAt_integral _ _ _ _ _).2]
  conv_rhs => rw [← D.pieces A,map_sum,Rows.pairing,Matrix.mul_sum,trace_sum,Complex.re_sum,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [amplitudes,shifts,map_smul,Rows.pairing,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Rows.real_part,← mul_assoc,freq,kernel_shifts]

end Magnets.Wave
