import Gibbs.Radical.Norm

/-! # The entropy drop pays for the squared optimizer discrepancy -/
noncomputable section
open Real Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Radical
open Feedback CkgGap
variable {μ κ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] {ρ σ : State μ} {τ ν : State κ} {X Y Z : Op μ}
  {p q x y s t a b c u v r ε δ : ℝ} {f : Op κ →⋆ₐ[ℂ] Op μ}
lemma trial_remainder (ρ σ : State μ) (h : t ∈ Set.Ioo (0:ℝ) 1) (X : Op μ) :
    (1-t)*matHsNorm (root σ.mat * (ρ.optimizer σ t-X))^2 ≤ ρ.flux σ t - ρ.trial σ t X := by
  rw [hs,ρ.mean_sq_rev σ,State.trial_gap _ _ h,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  have e : ρ.mixed σ (ρ.optimizer σ t-X) = ρ.optimum σ t - ρ.mixed σ X := by
    rw [←ρ.mixed_surj σ (ρ.optimum σ t)]
    simp only [State.mixed,State.optimizer,Matrix.sub_mul,Matrix.mul_sub]
  rw [e,Matrix.sub_apply,norm_sub_rev,←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (mul_nonneg h.1.le (ρ.pos i))) (sq_nonneg _)

def rest (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (t : ℝ) :=
  root σ.mat * (ρ.optimizer σ t - f ((ρ.onAlgebra f).optimizer (σ.onAlgebra f) t))

lemma rest_bound (ρ σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
    matHsNorm (rest ρ σ f t)^2 ≤
    (ρ.flux σ t - (ρ.onAlgebra f).flux (σ.onAlgebra f) t)/(1-t) := by
  apply (le_div_iff₀' (sub_pos.mpr h.2)).mpr
  rw [← State.trial_max (ρ.onAlgebra f) (σ.onAlgebra f) h]
  have e (Y : Op κ) : (ρ.onAlgebra f).trial (σ.onAlgebra f) t Y = ρ.trial σ t (f Y) := by
    simp only [State.trial,State.onAlgebra_mean,map_mul,embed_star]
  rw [e]
  exact trial_remainder ρ σ h _

lemma isometry (σ : State μ) (f : Op κ →⋆ₐ[ℂ] Op μ) (Y : Op κ) :
    matHsNorm (root σ.mat * f Y) = matHsNorm (root (σ.onAlgebra f).mat * Y) := by
  apply (sq_eq_sq₀ (matHsNorm_nonneg _) (matHsNorm_nonneg _)).mp
  rw [hs,hs,State.onAlgebra_mean,map_mul,embed_star]

lemma rest_small (u : ρ.Faithful) (v : σ.Faithful) (e : Half ρ σ)
    (f : Op κ →⋆ₐ[ℂ] Op μ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    matHsNorm (rest ρ σ f t) ≤ 4 := by
  rw [rest,Matrix.mul_sub]
  apply (Ordered.hs_sub _ _).trans
  rw [isometry]
  exact (add_le_add (uniform h u v e) (uniform h (State.onAlgebra_faithful u f)
    (State.onAlgebra_faithful v f) (e.restrict f))).trans (by norm_num)

end Gibbs.Radical
