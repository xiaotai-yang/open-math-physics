import Magnets.Noise.Integral
import Gibbs.Equilibrium.RealMean
import Gibbs.Contraction.Diagonal

/-! # Finite projective measurements in a chosen spectral frame -/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets
variable {d R : ℕ} {S : Sample d} {t u J γ : ℝ}

open scoped ComplexOrder
open Equilibrium Contraction
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Energy ι) (ρ : State ι)

def prob (i : ι) := (D.toBasis ρ.mat i i).re

lemma prob_nn (i : ι) : 0 ≤ prob D ρ i :=
  (Complex.nonneg_iff.mp ((ρ.psd.conjTranspose_mul_mul_same D.U).diag_nonneg (i := i))).1

lemma prob_total : ∑ i, prob D ρ i = 1 := by
  unfold prob
  change ∑ i, ((D.toBasis ρ.mat).diag i).re = _
  rw [← Complex.re_sum,← Matrix.trace,D.trace_toBasis,ρ.trace_mat,Complex.one_re]

lemma measured {A : Op ι} (f : ι → ℝ)
    (w : D.toBasis A = diagonal (fun i => (f i:ℂ))) :
    avg ρ A = ∑ i, prob D ρ i * f i := by
  rw [avg,State.mean,← D.trace_toBasis,D.toBasis_mul,w,Matrix.trace,Complex.re_sum]
  simp [prob,Matrix.mul_diagonal,Complex.mul_re]

lemma first_moment : avg ρ D.mat = ∑ i, prob D ρ i * D.E i :=
  measured D ρ _ D.toBasis_mat

lemma second_moment : avg ρ (D.mat*D.mat) = ∑ i, prob D ρ i * (D.E i)^2 :=
  measured D ρ _ (by
    rw [D.toBasis_mul,D.toBasis_mat,diagonal_mul_diagonal]
    simp only [sq,Complex.ofReal_mul])

lemma variance_identity {a : ℝ} (e : avg ρ D.mat = a) :
    ∑ i, prob D ρ i * (D.E i-a)^2 = avg ρ (D.mat*D.mat) - a^2 := by
  have r : ∀ x y : ℝ, x * (y-a)^2 = x*y^2 - x*y*(2*a) + x*a^2 := by intros;ring
  simp_rw [r]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,prob_total,
    ← first_moment,← second_moment,e]
  ring

lemma measured_eigenstate (i : ι) (f : ι → ℝ) {A : Op ι}
    (w : D.toBasis A = diagonal (fun j => (f j:ℂ))) :
    avg (D.eigenstate i) A = f i := by
  rw [avg,State.mean_diag]
  simp only [Energy.eigenstate,← Matrix.mul_assoc]
  change (∑ j, ((if j = i then 1 else 0 : ℝ):ℂ) * D.toBasis A j j).re = _
  rw [w,sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma first_pure (i : ι) : avg (D.eigenstate i) D.mat = D.E i :=
  measured_eigenstate D i _ D.toBasis_mat

lemma second_pure (i : ι) : avg (D.eigenstate i) (D.mat*D.mat) = (D.E i)^2 :=
  measured_eigenstate D i (fun j => (D.E j)^2) (by
    rw [D.toBasis_mul,D.toBasis_mat,diagonal_mul_diagonal]
    simp only [sq,Complex.ofReal_mul])

lemma diameter_bound [Nonempty ι] (m : avg ρ D.mat = 0)
    {B : ℝ} (b : ∀ i j, (D.E i-D.E j)^2 ≤ B) : ‖D.mat‖^2 ≤ B := by
  have R := Real.sq_sqrt ((sq_nonneg _).trans (b (Classical.arbitrary ι) (Classical.arbitrary ι)))
  suffices h : ‖D.mat‖ ≤ √B by exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq R
  rw [← D.toBasis_norm,D.toBasis_mat,l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs]
  have c : ∑ j, prob D ρ j * (D.E i-D.E j) = D.E i := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,← sum_mul,prob_total,one_mul,← first_moment,m,sub_zero]
  conv_lhs => rw [← c,← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  have q : ∑ j, prob D ρ j * √B = √B := by rw [← sum_mul,prob_total,one_mul]
  refine le_trans (sum_le_sum fun j _ => ?_) q.le
  rw [norm_mul,Real.norm_of_nonneg (prob_nn _ _ _),Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (prob_nn _ _ _)
  exact le_of_sq_le_sq (by rw [sq_abs,R]; exact b i j) (sqrt_nonneg _)

end Magnets
