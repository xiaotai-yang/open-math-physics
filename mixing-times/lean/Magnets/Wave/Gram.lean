import Gibbs.Rows.Multiply

/-!
# A real-time quadratic form and its Gram matrix
This is the Hilbert-space weight in the two-copy comparison. We normalize
the hyperbolic secant to have unit mass.
-/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

def kernel (v : ℝ) := 2*CKG.sechWeight v
def weight (t : ℝ) := 2*Rows.density t

lemma weight_pos (t : ℝ) : 0 < weight t := mul_pos zero_lt_two (Rows.density_pos t)
lemma weight_int : Integrable weight := Rows.density_integrable.const_mul 2

lemma kernel_zero : kernel 0 = 1 := by norm_num [kernel,CKG.sechWeight]

lemma kernel_symm (u : ℝ) : kernel (-u) = kernel u := by
  simp only [kernel,CKG.sechWeight,neg_neg]
  rw [add_comm]

lemma weight_total : (∫ t, weight t) = 1 := by
  have h := congrArg Complex.re (Rows.transform 0)
  have e := integral_re (Rows.density_int 0)
  change (∫ t, ((Rows.density t:ℂ)*phase 0 t).re) = (∫ t, (Rows.density t:ℂ)*phase 0 t).re at e
  rw [← e] at h
  simp only [phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.ofReal_re] at h
  unfold weight
  rw [integral_const_mul,h]
  exact kernel_zero

def gram (K : ι → ι → ℝ) (V : ι → Op μ) :=
  ∑ i, ∑ j, K i j * (Rows.pairing (V i) (V j)).re

def oscillate (f : ι → ℝ) (V : ι → Op μ) (t : ℝ) := fun i => phase (f i) t • V i

lemma pairing_smul (U V : Op μ) (z w : ℂ) :
    Rows.pairing (z • U) (w • V) = (star z*w) * Rows.pairing U V := by
  rw [Rows.pairing,Rows.pairing,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

lemma phase_pair (x y t : ℝ) : star (phase x t)*phase y t = phase (y-x) t := by
  rw [phase_star,sub_eq_neg_add,phase_plus]

omit [Fintype ι] in
lemma weighted_entry (V : ι → Op μ) (f : ι → ℝ) (i j : ι) :
    let g := fun t => weight t * (Rows.pairing (oscillate f V t i) (oscillate f V t j)).re
    Integrable g ∧ (∫ t, g t) = kernel (f j - f i) * (Rows.pairing (V i) (V j)).re := by
  let w := Rows.pairing (V i) (V j)
  let h := fun t => ((Rows.density t:ℂ)*phase (f j-f i) t)*w
  have i₀ : Integrable h := (Rows.density_int _).mul_const w
  have p (t : ℝ) :
      weight t * (Rows.pairing (oscillate f V t i) (oscillate f V t j)).re = 2*(h t).re := by
    simp only [oscillate,pairing_smul,phase_pair,weight,h,mul_assoc,Rows.real_part,w]
  dsimp only
  simp_rw [p]
  refine ⟨i₀.re.const_mul _,?_⟩
  have b := integral_re i₀
  change (∫ t, (h t).re) = (∫ t, h t).re at b
  rw [integral_const_mul,b]
  unfold h
  erw [integral_mul_const w (fun t => (Rows.density t:ℂ)*phase (f j-f i) t),Rows.transform]
  rw [Rows.real_part,kernel,mul_assoc]

lemma weighted_gram (K : ι → ι → ℝ) (V : ι → Op μ) (f : ι → ℝ) :
    let g := fun t => weight t * gram K (oscillate f V t)
    Integrable g ∧ (∫ t, g t) = gram (fun i j => K i j * kernel (f j-f i)) V := by
  let b := fun i j t => (Rows.pairing (oscillate f V t i) (oscillate f V t j)).re
  have w (i j : ι) : Integrable (fun t => K i j * (weight t * b i j t)) :=
    (weighted_entry V f i j).1.const_mul _
  have e (t : ℝ) : weight t * gram K (oscillate f V t) =
      ∑ i, ∑ j, K i j * (weight t*b i j t) := by
    simp only [gram,Finset.mul_sum,b]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  dsimp only
  simp_rw [e]
  have q (i : ι) := integrable_finset_sum univ (fun j _ => w i j)
  refine ⟨integrable_finset_sum _ (fun i _ => q i),?_⟩
  rw [integral_finset_sum _ (fun i _ => q i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => w i j)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,mul_assoc]
  exact congrArg (fun z => K i j * z) (weighted_entry V f i j).2

end Magnets.Wave
