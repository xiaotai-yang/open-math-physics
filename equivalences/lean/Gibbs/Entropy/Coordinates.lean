import Gibbs.Entropy.Path

/-!
# Coordinates of the three terms in the quadratic problem
-/
noncomputable section
open Matrix Finset Real
open scoped Matrix.Norms.L2Operator
namespace Gibbs.State
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ σ : State ι)

lemma mixed_surj (M : Op ι) : ρ.mixed σ (σ.U * M * ρ.Uᴴ) = M := by
  simp only [mixed, Matrix.mul_assoc, star_mul_U, mul_one]
  rw [← Matrix.mul_assoc, star_mul_U, one_mul]

lemma mixed_star (X : Op ι) : σ.mixed ρ Xᴴ = (ρ.mixed σ X)ᴴ := by
  simp only [mixed,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma mean_re (X : Op ι) : (ρ.mean X).re =
    ∑ i, ∑ j, ρ.p i * (ρ.overlap σ i j * ρ.mixed σ X j i).re := by
  rw [mean, trace_mixed ρ σ, mat, eval_overlap, trace_pair]
  simp only [Complex.re_sum, diagonal_mul, id, mul_assoc, Complex.re_ofReal_mul]

lemma mean_sq (X : Op ι) : (ρ.mean (Xᴴ * X)).re =
    ∑ i, ∑ j, ρ.p i * ‖ρ.mixed σ X j i‖ ^ 2 := by
  have k : ρ.Uᴴ * (Xᴴ * X * ρ.U) = (ρ.mixed σ X)ᴴ * ρ.mixed σ X := by
    simp only [mixed,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,U_cancel]
  rw [mean_diag,k]
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Matrix.mul_apply,
    conjTranspose_apply, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (star _),Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]

lemma mean_sq_rev (X : Op ι) : (σ.mean (X * Xᴴ)).re =
    ∑ i, ∑ j, σ.p j * ‖ρ.mixed σ X j i‖ ^ 2 := by
  have e := σ.mean_sq ρ Xᴴ
  rw [conjTranspose_conjTranspose, ρ.mixed_star σ, sum_comm] at e
  simpa only [conjTranspose_apply,norm_star] using e

lemma positive_square (X : Op ι) : 0 ≤ (ρ.mean (Xᴴ * X)).re := by
  rw [ρ.mean_sq ρ]
  exact sum_nonneg fun i _ => sum_nonneg fun _ _ => mul_nonneg (ρ.pos i) (sq_nonneg _)

/-- The trial value. It is affine separately in each of the two states. -/
def trial (t : ℝ) (X : Op ι) :=
  2 * (ρ.mean X).re - t * (ρ.mean (Xᴴ*X)).re - (1-t) * (σ.mean (X*Xᴴ)).re

lemma trial_sum (t : ℝ) (X : Op ι) :
    ρ.trial σ t X = ∑ i, ∑ j, (2 * ρ.p i * (ρ.overlap σ i j * ρ.mixed σ X j i).re -
      denom (ρ.p i) (σ.p j) t * ‖ρ.mixed σ X j i‖^2) := by
  rw [trial,ρ.mean_re σ,ρ.mean_sq σ,ρ.mean_sq_rev σ]
  simp only [Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold denom
  ring

end Gibbs.State
