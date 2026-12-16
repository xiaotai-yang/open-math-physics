import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The primitive of a real polynomial and a mean value formula -/
noncomputable section
open Polynomial Finset Real Filter
namespace Gibbs.Threshold
variable {p q g h : ℝ[X]} {a b c x y z δ ε ζ L M C : ℝ}

theorem primitive (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q i j =>
    obtain ⟨u,e,a⟩ := i
    obtain ⟨v,f,b⟩ := j
    exact ⟨u+v,by rw [map_add,e,f],by rw [eval_add,a,b,add_zero]⟩
  | monomial n x =>
    refine ⟨monomial (n+1) (x/(↑(n+1):ℝ)),?_,?_⟩
    · rw [derivative_monomial,Nat.add_sub_cancel,div_mul_cancel₀ _ (by positivity)]
    rw [eval_monomial,zero_pow (by omega),mul_zero]

lemma point (p : ℝ[X]) (l : x ≤ y) :
    ∃ z ∈ Set.Icc x y, p.eval y - p.eval x = (derivative p).eval z * (y-x) := by
  rcases l.eq_or_lt with rfl|m
  · exact ⟨_,⟨le_rfl,le_rfl⟩,by rw [sub_self,sub_self,mul_zero]⟩
  obtain ⟨w,⟨a,b⟩,e⟩ := exists_hasDerivAt_eq_slope _ _ m p.differentiable.continuous.continuousOn
    (fun t _ => p.hasDerivAt t)
  exact ⟨w,⟨a.le,b.le⟩,((eq_div_iff (sub_pos.mpr m).ne').mp e).symm⟩

lemma growth (h : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ (derivative p).eval z)
    (j : 0 ≤ x) (l : x ≤ y) (k : y ≤ 1) : p.eval x ≤ p.eval y := by
  obtain ⟨z,⟨u,v⟩,e⟩ := point p l
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (h z ⟨j.trans u,v.trans k⟩) (sub_nonneg.mpr l))

end Gibbs.Threshold
