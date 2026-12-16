import Gibbs.Radical.Ceiling

/-! # Uniform Hilbert–Schmidt bounds for the optimizers -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
private lemma scalar_bound (u : 0 < p) (v : 0 < q) (h : t ∈ Set.Icc (0:ℝ) 1) :
    q*(p/State.denom p q t)^2 ≤ p^2/q+q := by
  have d := State.denom_pos u v h
  rcases le_total p q with b|b
  · have e : p ≤ State.denom p q t := by unfold State.denom; nlinarith [h.2]
    have g := (div_le_one d).mpr e
    have z := div_pos u d
    have r : (p/State.denom p q t)^2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_right v.le r).trans (le_add_of_nonneg_left (by positivity))
  · have e : q ≤ State.denom p q t := by unfold State.denom; nlinarith [h.1]
    have g := div_le_div_of_nonneg_left u.le v e
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_pos u d).le g 2) v.le)
    rw [show q*(p/q)^2 = p^2/q by field_simp]
    exact le_add_of_nonneg_right v.le

lemma hs (σ : State μ) (Y : Op μ) :
    matHsNorm (root σ.mat * Y)^2 = (σ.mean (Y*Yᴴ)).re := by
  rw [matHsNorm_sq,matHsNormSq,matInner,conjTranspose_mul,root_star,
    ←Matrix.mul_assoc,Matrix.mul_assoc Yᴴ,square σ.psd,Matrix.mul_assoc,
    trace_mul_comm Yᴴ,Matrix.mul_assoc]
  rfl

lemma optimizer_sq (h : t ∈ Set.Icc (0:ℝ) 1) (u : ρ.Faithful) (v : σ.Faithful) :
    matHsNorm (root σ.mat * ρ.optimizer σ t)^2 ≤ ρ.flux σ 0 + (σ.mean (1*1ᴴ)).re := by
  rw [hs,ρ.mean_sq_rev σ,ρ.mean_sq_rev σ,State.flux,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have e : ρ.mixed σ 1 j i = star (ρ.overlap σ i j) := by
    rw [←conjTranspose_apply,State.overlap,conjTranspose_mul,conjTranspose_conjTranspose,
      State.mixed,one_mul]
  rw [e,State.optimizer,State.mixed_surj,State.optimum,of_apply,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,norm_star,mul_pow,sq_abs,←mul_assoc,←add_mul]
  simpa only [State.denom,zero_mul,sub_zero,one_mul,zero_add] using
    mul_le_mul_of_nonneg_right (scalar_bound (u i) (v j) h) (sq_nonneg ‖ρ.overlap σ i j‖)

lemma uniform (h : t ∈ Set.Icc (0:ℝ) 1) (u : ρ.Faithful) (v : σ.Faithful)
    (e : Half ρ σ) : matHsNorm (root σ.mat * ρ.optimizer σ t) ≤ 2 := by
  have y := optimizer_sq h u v
  rw [←optimal_zero ρ v,conjTranspose_one,mul_one,State.mean_one,Complex.one_re] at y
  nlinarith [e.endpoint (ρ.optimizer σ 0)]

end Gibbs.Radical
