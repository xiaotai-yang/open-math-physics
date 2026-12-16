import Gibbs.Continuation.Propagation

/-! # A zero-free disk in one more field bounds its normalized insertion -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
lemma local_activity (p : 0 < δ) : ∃ η : ℝ, 0 < η ∧
    ∀ y : ℂ, ‖y‖ < η → ∃ u : ℂ, ‖u‖ < δ ∧ activity u = y := by
  obtain ⟨r,h,b⟩ := Metric.continuousAt_iff.mp
    (Complex.differentiableAt_log Complex.one_mem_slitPlane).continuousAt δ p
  refine ⟨min 1 r,lt_min one_pos h,?_⟩
  intro y hy
  obtain ⟨a,c⟩ := lt_min_iff.mp hy
  have t : dist (1+y) 1 = ‖y‖ := by simp [dist_eq_norm]
  have l : 1+y ≠ 0 := by
    intro k
    rw [← t,k] at a
    simp at a
  have q := b (t.trans_lt c)
  rw [Complex.log_one,dist_zero_right] at q
  exact ⟨-Complex.log (1+y),by rwa [norm_neg],by simp [activity,Complex.exp_log l]⟩

lemma insertion (p : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ X Y : ℂ, X ≠ 0 → (∀ u : ℂ, ‖u‖ < δ → X + activity u * Y ≠ 0) →
      ‖Y / X‖ ≤ C := by
  obtain ⟨r,h,e⟩ := local_activity p
  refine ⟨1/r,by positivity,?_⟩
  intro X Y a j
  by_contra! b
  rw [norm_div] at b
  have i := norm_pos_iff.mpr a
  have q := (div_lt_div_iff₀ h i).mp b
  rw [one_mul,mul_comm] at q
  have v : 0 < ‖Y‖ := pos_of_mul_pos_right (i.trans q) h.le
  obtain ⟨u,t,k⟩ := e (-X / Y) (by rw [norm_div,norm_neg];exact (div_lt_iff₀ v).mpr q)
  apply j u t
  rw [k,div_mul_cancel₀ _ (norm_pos_iff.mp v),add_neg_cancel]

end Gibbs.Continuation
