import Gibbs.Ordered.Approximation
import Gibbs.Analysis.Duhamel

/-! # Quadratic error in the first order expansion of a unitary orbit -/
noncomputable section
open Finset Real MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Gibbs
open CKG
namespace Ordered

variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℝ} {y : κ → ℝ}
  {a b : κ → ι → ℂ} {δ ε C s t z : ℝ}
open Matrix CkgGap
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B : Op μ}
  {D X : Energy μ} {T : Op μ →ₗ[ℂ] Op μ}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma variation {f g k : ℝ → Y} (df : ∀ s, HasDerivAt f (g s) s)
    (dg : ∀ s, HasDerivAt g (k s) s) (h : ∀ s, ‖k s‖ ≤ C) (ht : 0 ≤ t) :
    ‖f t - f 0 - t • g 0‖ ≤ C*t^2 := by
  have w (s : ℝ) (hs : 0 ≤ s) : ‖g s-g 0‖ ≤ C*s := by
    simpa only [mul_zero, sub_zero] using norm_change (B := fun u => C*u) (b := fun _ => C)
      hs dg (fun u => by simpa using (hasDerivAt_id' u).const_mul C) (fun u _ => h u)
  have j (s : ℝ) : HasDerivAt (fun u => f u - u • g 0) (g s-g 0) s := by
    simpa only [one_smul] using (df s).sub ((hasDerivAt_id' s).smul_const (g 0))
  have c := (norm_nonneg _).trans (h 0)
  have m := norm_change (B := fun u => (C*t)*u) (b := fun _ => C*t)
    ht j (fun u => by simpa using (hasDerivAt_id' u).const_mul (C*t))
    (fun u hu => (w u hu.1).trans (mul_le_mul_of_nonneg_left hu.2 c))
  dsimp only at m
  rwa [zero_smul,sub_zero,mul_zero,sub_zero,sub_right_comm,mul_assoc,←sq] at m

lemma evo_comm {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (L : Z →L[ℂ] Z) (t : ℝ) : Commute L (evolution L t) :=
  ((Commute.refl L).smul_right (t:ℂ)).exp_right

lemma path_deriv (L : Generator μ) (F : Op μ →L[ℝ] Y) (A : Op μ) (t : ℝ) :
    HasDerivAt (fun s => F (flow L s A)) (F (flow L t (L A))) t := by
  have c : Commute L (flow L t) := evo_comm _ _
  have u := F.hasFDerivAt.comp_hasDerivAt t
    (@orbit_deriv (Op μ) _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _) L A t)
  have v := DFunLike.congr_fun c.eq A
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply] at v
  rw [←v]
  exact u

theorem path_error (L : Generator μ) (F : Op μ →L[ℝ] Y) (A : Op μ)
    (h : ∀ s, ‖F (flow L s (L (L A)))‖ ≤ C) (ht : 0 ≤ t) :
    ‖F (flow L t A-A-(t:ℂ) • L A)‖ ≤ C*t^2 := by
  have u := variation (path_deriv L F A) (path_deriv L F (L A)) h ht
  rw [flow_zero,ContinuousLinearMap.one_apply,ContinuousLinearMap.one_apply] at u
  rw [map_sub,map_sub,Complex.coe_smul,map_smul]
  exact u

end Ordered
end Gibbs
