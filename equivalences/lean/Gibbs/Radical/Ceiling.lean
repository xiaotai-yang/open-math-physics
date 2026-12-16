import Gibbs.Radical.Scalar

/-! # A relative density bound gives a uniform endpoint estimate -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
def Half (ρ σ : State μ) :=
  ∀ X, (1/2:ℝ) * (ρ.mean (X*Xᴴ)).re ≤ (σ.mean (X*Xᴴ)).re

lemma Half.restrict (h : Half ρ σ) (f : Op κ →⋆ₐ[ℂ] Op μ) :
    Half (ρ.onAlgebra f) (σ.onAlgebra f) := by
  intro Y
  rw [State.onAlgebra_mean,State.onAlgebra_mean,map_mul,embed_star]
  exact h _

lemma penalty (ρ : State μ) (X : Op μ) :
    2*(ρ.mean X).re - (1/2:ℝ)*(ρ.mean (X*Xᴴ)).re ≤ 2 := by
  have t := ρ.positive_square (Xᴴ-(1+1))
  simp only [conjTranspose_sub,conjTranspose_add,conjTranspose_one,conjTranspose_conjTranspose,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,mul_one,one_mul,
    State.mean_add,State.mean_diff,State.mean_one,State.mean_star,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.star_def,Complex.conj_re] at t
  linarith

lemma Half.endpoint (h : Half ρ σ) (X : Op μ) : ρ.trial σ 0 X ≤ 2 := by
  rw [State.trial,zero_mul,sub_zero,sub_zero,one_mul]
  exact (sub_le_sub_left (h X) _).trans (penalty ρ X)

lemma optimal_zero (ρ : State μ) (v : σ.Faithful) :
    ρ.trial σ 0 (ρ.optimizer σ 0) = ρ.flux σ 0 := by
  rw [State.trial_sum,State.flux,State.optimizer,State.mixed_surj]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have k := v j
  simp only [State.optimum,of_apply,State.denom,zero_mul,sub_zero,one_mul,zero_add]
  have r (a : ℝ) (w : ℂ) :
      (w * ((a:ℂ) * star w)).re = a * ‖w‖^2 := by
    rw [mul_left_comm,Complex.star_def,Complex.mul_conj,Complex.re_ofReal_mul,
      Complex.ofReal_re,Complex.sq_norm]
  rw [r,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_star,mul_pow,sq_abs]
  field_simp
  ring

end Gibbs.Radical
