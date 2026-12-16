import Gibbs.MultiSquare.Energy

/-! # Patch energy of a filtered amplitude -/
noncomputable section
open Matrix Finset Real Filter
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker Polynomial
namespace Gibbs.MultiSquare
open CkgGap Rotation Deflection LocalAverage SpatialGradient Response
open Threshold Detector Watch LevelExclusion
variable {μ : Type} [Fintype μ] [DecidableEq μ] {A B Y Z P : Op μ} {ρ : State μ}
  {R r s n ℓ w m j k l K : ℕ} {H : Sample 2} {F : Family 2} {Λ I S Q T : Region 2}
  {J c C b θ ε δ γ v t u a M L η W D N ζ β : ℝ} {x y z : Site 2} {U V : Op H.Space}
  {f : Site 2 → Op H.Space} {σ : State H.Space} {p g : ℝ[X]}

lemma filtered (g : ∀ i : H.sites, ∀ j : Axis,
      Gradient H.energy (onsite H.sites (i,j)) U (σ.eval sqrt) c)
    (h : ‖U‖ ≤ L) (r : ℕ) (x : Site 2) :
    Rows.patch H.energy (patch H.sites r x) (U*σ.eval sqrt) ≤
      3 * vol 2 r * (2*(factor*c^2)) + 2*L^2 * localE H σ r x := by
  have k := factor_nn
  apply le_trans _ (add_le_add (count H.sites x r (show 0 ≤ 2*(factor*c^2) by positivity))
    (le_refl _))
  rw [localE,Rows.patch,Rows.patch,Finset.mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases t : i.1.val ∈ patch H.sites r x
  · rw [if_pos t,if_pos t,if_pos t]
    apply (filter_cost (g i.1 i.2)).trans
    rw [mul_add,←mul_assoc 2 (‖U‖^2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) zero_le_two)
      (Rows.energy_nonneg _ _ _))
  rw [if_neg t,if_neg t,if_neg t,mul_zero,zero_add]

end Gibbs.MultiSquare
