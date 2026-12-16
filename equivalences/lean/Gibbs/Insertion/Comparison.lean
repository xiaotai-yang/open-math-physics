import Gibbs.Insertion.Speed
import Gibbs.Insertion.Least

/-! # A derivative comparison that retains the exact initial constant -/
noncomputable section
open Real Finset
namespace Gibbs.Insertion

variable {d n m N s r t k R h : ℕ} {Λ X Y S T Q I Z : Region d}
  {a b c u v x y J M K L δ ε : ℝ}
variable {f : ℂ → ℂ} {ρ β l₀ τ : ℝ}

lemma improve_path {g : ℝ → ℂ} (p : 0 ≤ u) (w : 0 ≤ L) (v : 0 ≤ c)
    (h : ‖g 0‖ ≤ a * exp b * L)
    (e : ∀ t ∈ Set.Icc 0 u, ∃ y : ℂ, HasDerivAt g y t ∧
      ‖y‖ ≤ K/2*L*(exp (b+c*t)*c)) :
    ‖g u‖ ≤ max a (K/2) * exp (b+c*u) * L := by
  let Q := max a (K/2)
  let B (t : ℝ) := Q*L*exp (b+c*t)
  let dB (t : ℝ) := Q*L*(exp (b+c*t)*c)
  have d (t : ℝ) : HasDerivAt B (dB t) t := by
    have z : HasDerivAt (fun t => b+c*t) c t := by
      simpa using (((hasDerivAt_id' t).const_mul c).const_add b)
    exact z.exp.const_mul _
  have t (x : ℝ) (i : x ∈ Set.Icc 0 u) : HasDerivAt g (deriv g x) x :=
    (e x i).choose_spec.1.differentiableAt.hasDerivAt
  have z : ‖g 0‖ ≤ B 0 := by
    unfold B
    rw [mul_zero,add_zero,mul_right_comm]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le) w)
  rw [mul_right_comm]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := g) (f' := deriv g) (fun x i => (t x i).continuousAt.continuousWithinAt)
    (fun x i => (t x (Set.Ico_subset_Icc_self i)).hasDerivWithinAt) z d
    ?_ (Set.right_mem_Icc.mpr p)
  intro x i
  obtain ⟨y,o,j⟩ := e x (Set.Ico_subset_Icc_self i)
  rw [o.deriv]
  exact j.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right a (K/2)) w) (by positivity))

end Gibbs.Insertion

