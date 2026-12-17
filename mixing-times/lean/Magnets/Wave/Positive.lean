import Magnets.Wave.Gram

/-!
# A positivity identity for shifted frequencies
If r = exp(x/4) and q = exp(y/4) then
(r + q) k(y-x) = √r √q k((y-x)/2) (1 + k(y-x)).
It gives a contraction with constant exactly one at each transfer.
-/
noncomputable section
open Gibbs Matrix Finset Real CkgGap MeasureTheory
open Gibbs.Ordered Gibbs.Regularization
open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
namespace Magnets.Wave
variable {μ ι : Type} [Fintype μ] [Fintype ι] {a b s t u v x y : ℝ}

def Positive (K : ι → ι → ℝ) :=
  ∀ (μ : Type) [Fintype μ] (V : ι → Op μ), 0 ≤ gram K V

lemma gram_one (V : ι → Op μ) :
    gram (fun _ _ => 1) V = matHsNorm (∑ i, V i)^2 := by
  simpa only [gram,one_mul,one_smul,star_one,Complex.re_sum] using
    (Rows.square_sum (fun _ => 1) V).symm

lemma positive_one : Positive (fun _ _ : ι => (1:ℝ)) :=
  by
    intro μ _ V
    rw [gram_one]
    exact sq_nonneg _

lemma Positive.add {K H : ι → ι → ℝ} (p : Positive K) (q : Positive H) :
    Positive (fun i j => K i j + H i j) := by
  intro μ _ V
  simpa only [gram,add_mul,sum_add_distrib] using add_nonneg (p μ V) (q μ V)

lemma real_scale (U V : Op μ) (a b : ℝ) :
    (Rows.pairing ((a:ℂ) • U) ((b:ℂ) • V)).re = a*b*(Rows.pairing U V).re := by
  rw [pairing_smul,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Rows.real_part]

lemma gram_scale (K : ι → ι → ℝ) (w : ι → ℝ) (V : ι → Op μ) :
    gram K (fun i => (w i:ℂ) • V i) =
      gram (fun i j => K i j * (w i*w j)) V := by
  simp only [gram,real_scale,mul_assoc]

lemma Positive.scale {K : ι → ι → ℝ} (p : Positive K) (w : ι → ℝ) :
    Positive (fun i j => K i j * (w i*w j)) := by
  intro μ _ V
  rw [← gram_scale]
  exact p μ _

lemma Positive.schur {K : ι → ι → ℝ} (p : Positive K) (f : ι → ℝ) :
    Positive (fun i j => K i j * kernel (f j-f i)) := by
  intro μ _ V
  rw [← (weighted_gram K V f).2]
  exact integral_nonneg fun t => mul_nonneg (weight_pos _).le (p μ _)

lemma positive_kernel (f : ι → ℝ) : Positive (fun i j => kernel (f j-f i)) := by
  simpa only [one_mul] using positive_one.schur f

lemma ratio (x y : ℝ) :
    kernel (y-x) = 2 * exp (x/4) * exp (y/4) / (exp (x/4)^2 + exp (y/4)^2) := by
  have a : exp ((y-x)/4) = exp (y/4)/exp (x/4) := by rw [sub_div,exp_sub]
  have b : exp (-(y-x)/4) = exp (x/4)/exp (y/4) := by rw [neg_sub,sub_div,exp_sub]
  rw [kernel,CKG.sechWeight,a,b]
  field_simp
  ring

lemma identity (x y : ℝ) :
    kernel (y-x) * (exp (x/4)+exp (y/4)) =
      ((1+kernel (y-x))*kernel (y/2-x/2)) * (exp (x/2/4)*exp (y/2/4)) := by
  have e (z : ℝ) : exp (z/4) = exp (z/2/4)^2 := by
    rw [sq,← exp_add]
    congr 1
    ring
  rw [ratio x y,ratio _ _,e x,e y]
  field_simp
  ring

lemma plus_kernel (f : ι → ℝ) :
    Positive (fun i j => kernel (f j-f i) * (exp (f i/4)+exp (f j/4))) := by
  simp_rw [identity]
  exact ((positive_one.add (positive_kernel f)).schur (fun i => f i/2)).scale
    (fun i => exp (f i/2/4))

lemma minus_kernel (f : ι → ℝ) :
    Positive (fun i j => kernel (f j-f i) * (exp (-f i/4)+exp (-f j/4))) := by
  have e (x y : ℝ) : kernel (-y - -x) = kernel (y-x) := by
    rw [show -y - -x = -(y-x) by ring,kernel_symm]
  simpa only [Pi.neg_apply,e] using plus_kernel (-f)

end Magnets.Wave
