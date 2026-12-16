import Gibbs.Insertion.Endpoint

/-! # Bounding a single insertion near either end -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

lemma Slope.estimate {g : ℝ → ℂ} (h : Slope g M β K L)
    (b : 0 < M) (p : 0 < β) (m : 0 ≤ K) (l : 0 ≤ L)
    (i : 0 ≤ u) (j : u ≤ M⁻¹) (v : u ≤ 1/4) :
    ‖g u‖ ≤ ‖g 0‖ + K/2*exp (height M β u*L) := by
  have a (x : ℝ) (e : x ∈ Set.Icc 0 u) : x ∈ band := ⟨e.1,by linarith [e.2]⟩
  have t (x : ℝ) (e : x ∈ Set.Icc 0 u) : HasDerivAt g (deriv g x) x :=
    (h x (a x e)).choose_spec.1.differentiableAt.hasDerivAt
  let B (x : ℝ) := ‖g 0‖ + K/2*exp (height M β x*L)
  have y (x : ℝ) (e : x ∈ Set.Icc 0 u) :
      HasDerivAt B (derivative M β K L x) x :=
    (front_deriv b e.1 _ _ _).const_add _
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := g) (f' := deriv g) (B := B) (B' := derivative M β K L)
    (fun x e => (t x e).continuousAt.continuousWithinAt)
    (fun x e => (t x (Set.Ico_subset_Icc_self e)).hasDerivWithinAt)
    (le_add_of_nonneg_right (by positivity))
    (fun x e => (y x e).continuousAt.continuousWithinAt)
    (fun x e => (y x (Set.Ico_subset_Icc_self e)).hasDerivWithinAt)
    ?_ (Set.right_mem_Icc.mpr i)
  intro x e
  obtain ⟨z,r,k⟩ := h x (a x (Set.Ico_subset_Icc_self e))
  rw [rim,min_eq_left (by linarith [e.2] : x ≤ 1/2-x)] at k
  rw [r.deriv]
  exact k.trans (derivative_large b p m l e.1 (e.2.le.trans j))

end Gibbs.Insertion

