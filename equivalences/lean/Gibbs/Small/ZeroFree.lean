import Gibbs.Small.Decrease

/-!
# Weak zero-freeness with arbitrary complex, noncommuting interactions

The proof never divides by the unknown partition function. The estimate
is uniform in the finite volume and also controls arbitrary local tests.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace Gibbs.Weak
variable {d : ℕ} {Λ X Y : Region d} {D V : Interaction d}
variable {A B H : Op (Bits Λ)} {M t : ℝ}

theorem Light.test_bound (w : Light Λ D) (u : X ⊆ Λ) (a : Supported X A) :
    ‖test (-total Λ D) A‖ ≤ 2 * ‖partition (total Λ D)‖ * fee X * ‖A‖ := by
  by_cases n : A = 0
  · simp [n,test]
  have p := mul_pos (fee_pos X) (norm_pos_iff.mpr n)
  rw [mul_assoc (2 * _), ← div_le_iff₀ p]
  have k (R : ℝ) (l : Limit (-total Λ D) R) :
      Limit (-total Λ D) (2 * (‖partition (total Λ D)‖ / 2) + R / 2) := by
    rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
    exact l.improve w
  apply le_trans _ (show 4 * (‖partition (total Λ D)‖ / 2) ≤
    2 * ‖partition (total Λ D)‖ by linarith)
  apply improve_by_half (Limit.exists_bound _) (fun _ h => h.1) k
  intro R hR
  rw [div_le_iff₀ p, ← mul_assoc]
  exact hR.at_zero u a

theorem Light.nonzero (w : Light Λ D) : partition (total Λ D) ≠ 0 := by
  intro h
  let H := -total Λ D
  have m := w.test_bound (Subset.refl Λ) (Supported.full (NormedSpace.exp (-H)))
  rw [h, norm_zero, mul_zero, zero_mul, zero_mul] at m
  exact test_inverse H (norm_le_zero_iff.mp m)

theorem zeroFree_of_zero {F : Family d} (h : ∀ S ∈ F, S.energy.mat = 0) : ZeroFree F := by
  intro R
  refine ⟨radius d R, radius_pos d R, fun S hs V r i => ?_⟩
  rw [h S hs, zero_add]
  exact (light_of_incident r i).nonzero

end Gibbs.Weak
