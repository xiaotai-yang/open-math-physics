import Gibbs.Radical.Derivative

/-! # Uniform bounds on the scalar displacement and its derivative -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
lemma size (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ) (s : ℝ) :
    |signal ρ σ f Z s| ≤ 2 * matHsNorm (rest ρ σ f (time s)) := by
  have u := matHsNorm_nonneg Z
  have l := matHsNorm_nonneg (rest ρ σ f (time s))
  rcases u.eq_or_lt with h | h
  · rw [signal,←h,div_zero,abs_zero]
    positivity
  rw [signal,abs_div,abs_of_pos h,abs_mul,abs_of_nonneg (weight_range s).1]
  apply (div_le_iff₀ h).mpr
  exact (mul_le_mul (weight_range s).2 (Skew.cauchy _ _) (abs_nonneg _)
    (by norm_num)).trans_eq (by ring)

lemma clock (s : ℝ) : time s ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (sq_nonneg _) (den_pos _).le,(div_le_iff₀ (den_pos _)).mpr ?_⟩
  rw [one_mul,den]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma control (u : ρ.Faithful) (v : σ.Faithful) (m : Half ρ σ)
    (f : Op κ →⋆ₐ[ℂ] Op μ) (Z : Op μ) : Controlled (reading ρ σ f Z) (drop ρ σ f) := by
  refine ⟨fun s h => (signal_deriv u v f Z h).continuousAt.continuousWithinAt,?_,?_⟩
  · have a := ρ.along_cts σ (ρ.covered_of_faithful σ v)
    have b := (ρ.onAlgebra f).along_cts (σ.onAlgebra f)
      (State.covered_of_faithful _ _ (State.onAlgebra_faithful v f))
    exact (a.sub b).comp (fun s _ => (derivative s).continuousAt.continuousWithinAt)
      (fun s _ => clock s)
  intro s h
  refine ⟨_,_,signal_deriv u v f Z ⟨h.1.le,h.2.le⟩,drop_deriv ρ v f h,?_,?_,?_⟩
  · exact ((le_abs_self _).trans (size ρ σ f Z s)).trans
      (by linarith [rest_small u v m f (clock s)])
  · have p : 0 ≤ bill ρ σ f s := (sq_nonneg _).trans (rest_bound _ _ _ (forward h))
    exact neg_nonpos.mpr (mul_nonneg p ((mul_nonneg (mul_nonneg (by norm_num) h.1.le)
      (sub_nonneg.mpr h.2.le)).trans (fast h)))
  · have w := pow_le_pow_left₀ (abs_nonneg _) (size ρ σ f Z s) 2
    rw [sq_abs,mul_pow] at w
    have j : matHsNorm (rest ρ σ f (time s))^2 ≤ bill ρ σ f s := rest_bound _ _ _ (forward h)
    have l := mul_le_mul (fast h) (w.trans (mul_le_mul_of_nonneg_left j (sq_nonneg _)))
      (sq_nonneg _) ((mul_nonneg (mul_nonneg (by norm_num) h.1.le) (sub_nonneg.mpr h.2.le)).trans
        (fast h))
    exact l.trans_eq (by ring)

end Gibbs.Radical
