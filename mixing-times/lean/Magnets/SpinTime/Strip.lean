import Mathlib.Analysis.Complex.Hadamard
import Gibbs.Recovery.ComplexTime

/-!
# Passing a dynamical estimate to imaginary time

A Gaussian weight absorbs any fixed exponential velocity. No bound uniform
in the Hilbert-space dimension is needed in the interior of the strip.
-/
noncomputable section
open Gibbs Matrix Finset Real
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Magnets.Ward
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C P Q U V : Op ι} {z w : ℂ}
variable {D : Energy ι} {K u t : ℝ}
variable {v M : ℝ}

open Complex.HadamardThreeLines

lemma mask_norm (z : ℂ) :
    ‖Complex.exp (z^2)‖ = exp (z.re^2-z.im^2) := by
  rw [Complex.norm_exp,sq,Complex.mul_re,sq,sq]

theorem strip_transfer {F : ℂ → ℂ} (p : Differentiable ℂ F)
    (m : ∀ z : ℂ, z.re ∈ Set.Icc (0:ℝ) 1 → ‖F z‖ ≤ M)
    (q : 0 < K)
    (e : ∀ x : ℝ, x = 0 ∨ x = 1 → ∀ t : ℝ, ‖F (x+t*Complex.I)‖ ≤ K*exp (v*|t|))
    (h : u ∈ Set.Icc (0:ℝ) 1) :
    ‖F u‖ ≤ K*exp (1+v^2) := by
  let Y := fun z => Complex.exp (z^2) * F z
  have g : Differentiable ℂ Y := by unfold Y;fun_prop
  have l : (u:ℂ) ∈ verticalClosedStrip 0 1 := h
  have bdd : BddAbove ((norm ∘ Y) '' verticalClosedStrip 0 1) := by
    refine ⟨exp 1*M,?_⟩
    rintro _ ⟨z,j,rfl⟩
    have y : z.re ∈ Set.Icc (0:ℝ) 1 := j
    change ‖Complex.exp (z^2)*F z‖ ≤ _
    rw [norm_mul,mask_norm]
    exact mul_le_mul (exp_le_exp.mpr (by nlinarith [y.1,y.2,sq_nonneg z.im]))
      (m _ y) (norm_nonneg _) (exp_nonneg _)
  have edge (z : ℂ) (j : z.re = 0 ∨ z.re = 1) : ‖Y z‖ ≤ K*exp (1+v^2) := by
    have k := e z.re j z.im
    rw [Complex.re_add_im] at k
    rw [show Y z = _ from rfl,norm_mul,mask_norm]
    apply (mul_le_mul_of_nonneg_left k (exp_nonneg _)).trans
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ q.le
    rw [exp_le_exp]
    have r : z.re^2 ≤ 1 := by rcases j with b|b <;> simp [b]
    nlinarith only [r,sq_nonneg (v-|z.im|),sq_abs z.im,sq_nonneg v,sq_nonneg z.im]
  have y := norm_le_interp_of_mem_verticalClosedStrip₀₁' _ l g.diffContOnCl bdd
    (fun z k => edge z (.inl k)) (fun z k => edge z (.inr k))
  rw [← Real.rpow_add (by positivity),sub_add_cancel,rpow_one] at y
  apply le_trans _ y
  rw [show Y u = _ from rfl,norm_mul,mask_norm,Complex.ofReal_im,Complex.ofReal_re]
  apply le_mul_of_one_le_left (norm_nonneg _)
  exact one_le_exp (by simp [sq_nonneg])

end Magnets.Ward
