import Gibbs.Feedback.Control

/-! # Contraction and uniqueness use only the ordinary operator norm -/
noncomputable section
open Real Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
namespace Gibbs.Feedback
open Direct Register Purity Alignment Double Remote Rotation Sandwich Weight
variable {d n m p q k s r : ℕ} {Λ : Region d} {x y z : Site d}
  {D : Layout d} {a b c u : ℝ}
  {B C : Kernel Λ (D.V Λ)}


lemma row_bound (h : Control D Λ p (need d p q) a B) (v : 0 ≤ a) (i : Λ) :
    ∑ j : Λ, ‖B i j‖ ≤ a * Weight.budget d := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Weight.row Λ i.val) v)
  rw [mul_sum]
  exact sum_le_sum fun j _ => (h i j).1.trans
    (mul_le_mul_of_nonneg_left (drops d p q i.val j.val) v)

lemma collapse (h : Control D Λ p (need d p q) a B) (v : 0 ≤ a)
    (g : 3*a*Weight.budget d ≤ 1/2) (X : Λ → Op (D.V Λ)) (e : stepMap B X = 0) :
    X = 0 := by
  funext i
  obtain ⟨j,_,m⟩ := exists_max_image univ (fun k => ‖X k‖) ⟨i,mem_univ _⟩
  have z : X j = action B X j := sub_eq_zero.mp (congrFun e j)
  have t : ‖X j‖ ≤ 1/2 * ‖X j‖ := by
    calc
      _ = ‖action B X j‖ := congrArg norm z
      _ ≤ ∑ k, ‖B j k‖ * ‖X j‖ := (norm_sum_le _ _).trans
        (sum_le_sum fun k l => (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (m k l) (norm_nonneg _)))
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right ((row_bound h v j).trans
          (by linarith only [g])) (norm_nonneg _)
  exact norm_le_zero_iff.mp ((m i (mem_univ _)).trans (by linarith only [t]))

theorem unique (h : Control D Λ p (need d p q) a B) (v : 0 ≤ a)
    (g : 3*a*Weight.budget d ≤ 1/2) : Function.Injective (stepMap B) := by
  intro X Y e
  apply sub_eq_zero.mp
  exact collapse h v g _ (by rw [map_sub,e,sub_self])

end Gibbs.Feedback
