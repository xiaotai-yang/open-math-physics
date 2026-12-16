import Gibbs.Rows.TimeBound

/-! # Positive integrals and the total mass of the Gaussian average -/
noncomputable section
open Real MeasureTheory Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace Gibbs
open CKG Regularization CkgGap
namespace Rows

variable {x y s t u v ν ω : ℝ}

lemma swap_nonnegative {f : ℝ → ℝ → ℝ} (m : StronglyMeasurable (Function.uncurry f))
    (p : ∀ x y, 0 ≤ f x y) (k : ∀ y, Integrable (fun x => f x y))
    (t : Integrable (fun y => ∫ x, f x y)) :
    Integrable (fun x => ∫ y, f x y) ∧
      (∫ x, ∫ y, f x y) = ∫ y, ∫ x, f x y := by
  have h : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine (integrable_prod_iff' m.aestronglyMeasurable).mpr ⟨ae_of_all _ k,?_⟩
    simp only [Function.uncurry_apply_pair,Real.norm_of_nonneg (p _ _)]
    exact t
  exact ⟨h.integral_prod_left,integral_integral_swap h⟩

lemma window_mass {F : ℝ → ℝ} (c : Continuous F) (k : Integrable F) (n : ∀ x, 0 ≤ F x) :
    Integrable (fun u => window u F) ∧
      (∫ u, window u F) = mass * ∫ v, F v := by
  have h (v : ℝ) : (∫ u, bell (v-u)*F v) = mass*F v := by
    rw [integral_mul_const,integral_sub_left_eq_self]
    rfl
  have e : Integrable (fun v => ∫ u, bell (v-u)*F v) := by
    simp_rw [h]
    exact k.const_mul _
  have m : Continuous (Function.uncurry (fun u v => bell (v-u)*F v)) := by
    unfold Function.uncurry bell
    fun_prop
  obtain ⟨b,p⟩ := swap_nonnegative m.stronglyMeasurable
    (fun _ _ => mul_nonneg (bell_pos _).le (n _)) (fun v => (bell_int.comp_sub_left v).mul_const _) e
  refine ⟨b,p.trans ?_⟩
  simp_rw [h]
  exact integral_const_mul _ _

end Rows
end Gibbs
