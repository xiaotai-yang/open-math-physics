import Gibbs.Loop.Failure

/-! # Two families refuting four higher-dimensional implications -/
noncomputable section
namespace Gibbs
open Loop
variable {d : ℕ}

lemma gauge_penalty (P : Polymer.Scale d 50 480) :
    ∃ K : ℝ, 0 < K ∧ Real.exp (-K) ≤ P.q ∧ Real.exp (-K)*2 ≤ P.q := by
  have h : 0 < P.q/2 := half_pos P.pos
  refine ⟨-Real.log (P.q/2),neg_pos.mpr (Real.log_neg h (by linarith [P.small])),?_⟩
  rw [neg_neg,Real.exp_log h]
  constructor <;> linarith

/-- Table 1 row 9. A single family has robust clustering even on every
open cube, yet boundary insensitivity fails already on the original samples. -/
theorem robust_not_boundary (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ (Robust F ∧ ¬Boundary F) ∧
      Robust (localize F) ∧ ¬Boundary (localize F) := by
  let U := frame hd
  obtain ⟨P⟩ := Polymer.scale d 50 480
  obtain ⟨K,h,t,_⟩ := gauge_penalty P
  have r := Gauge.all_open P (axis_count U) h.le t
  have n := no_boundary U P t
  exact ⟨Gauge.family Gauge.plain (axes U) K,Gauge.regular h.le _ _,
    ⟨r.weaken (subset_localize _),n⟩,r,fun b => n (b.weaken (subset_localize _))⟩

/-- Table 1 row 12. The perturbations in ZeroFree can be complex and
noncommuting. Even unperturbed clustering fails on the original samples. -/
theorem zeroFree_not_robust (hd : 3 ≤ d) :
    ∃ F : Family d, Regular F ∧ ¬Clusters F ∧ (ZeroFree F ∧ ¬Robust F) ∧
      ZeroFree (localize F) ∧ ¬Robust (localize F) := by
  let U := frame hd
  obtain ⟨P⟩ := Polymer.scale d 50 480
  obtain ⟨K,h,t,v⟩ := gauge_penalty P
  have r := Gauge.both_plates U.k P (axis_count U) h.le v
  have n := no_robust U P t
  exact ⟨Gauge.family (Gauge.plates U.k) (axes U) K,Gauge.regular h.le _ _,
    no_clusters U P t,⟨r.weaken (subset_localize _),n⟩,r,
    fun b => n (b.weaken (subset_localize _))⟩

theorem Verified.gauge (hd : 3 ≤ d) :
    (∃ F : Family d, Regular F ∧ (Robust F ∧ ¬Boundary F) ∧
      Robust (localize F) ∧ ¬Boundary (localize F)) ∧
    (∃ F : Family d, Regular F ∧ ¬Clusters F ∧ (ZeroFree F ∧ ¬Robust F) ∧
      ZeroFree (localize F) ∧ ¬Robust (localize F)) :=
  ⟨robust_not_boundary hd,zeroFree_not_robust hd⟩


end Gibbs
