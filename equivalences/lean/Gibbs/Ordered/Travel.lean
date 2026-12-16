import Gibbs.Ordered.Derivative

/-! # A dimension-free bound on the displacement of the two evolutions -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}

structure Errors (x : ι → ℝ) (y : κ → ℝ) (a b : κ → ι → ℂ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  one : weighted y (combine left x y a b) δ
  two : weighted y (combine right x y a b) δ

def price := (1+2*cost)*exp π

lemma price_pos : 0 < price := by
  have := cost_nonneg
  unfold price
  positivity

lemma retime (p : 0 ≤ δ) (r : |t| ≤ 1) :
    (1+2*cost)*(δ*exp (π*|t|)) ≤ price*δ := by
  have := cost_nonneg
  rw [price,mul_assoc,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_of_le_one_right pi_pos.le r)) p) (by positivity)

lemma weighted.filter_bound (h : weighted y a δ) (p : 0 ≤ δ) (x : ι → ℝ) (r : |t| ≤ 1) :
    ‖wave x y (filterModes fermi x y a) t‖ ≤ price*δ := by
  rw [wave_norm]
  exact (h.filtered p x t).trans (retime p r)

lemma weighted.smooth_bound (h : weighted y a δ) (p : 0 ≤ δ) (x : ι → ℝ) (r : |t| ≤ 1) :
    ‖wave x y (filterModes smooth x y a) t‖ ≤ price*δ := by
  rw [wave_norm]
  apply (smooth_kernel.bound p x h.base t).trans
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [cost_nonneg]) (by positivity))
    (retime p r)

lemma Errors.speed (k : Errors x y a b δ) (r : |t| ≤ 1) :
    ‖velocity x y a b t‖ ≤ 2*(price*δ) := by
  rw [velocity,norm_smul,Complex.norm_I,one_mul,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (k.two.smooth_bound k.nonneg x r)
    (k.one.smooth_bound k.nonneg x r))

lemma Errors.travel (k : Errors x y a b δ) (r : |t| ≤ 1) :
    ‖wave x y (combine modified x y a b) t - wave x y (combine modified x y a b) 0‖ ≤
       2*(price*δ) := by
  have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (wave_deriv x y a b s).hasDerivWithinAt)
    (fun s u => k.speed (abs_le.mpr u)) (by constructor <;> norm_num : (0:ℝ) ∈ Set.Icc (-1) 1)
    (abs_le.mp r)
  rw [sub_zero,Real.norm_eq_abs] at h
  exact h.trans (mul_le_of_le_one_right
    (mul_nonneg zero_le_two (mul_nonneg price_pos.le k.nonneg)) r)

end Ordered
end Gibbs
