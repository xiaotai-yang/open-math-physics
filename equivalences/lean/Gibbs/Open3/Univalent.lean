import Gibbs.Open3.Orders
import Gibbs.Open3.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Preserving the analytic orders in the physical field coordinate -/
noncomputable section
open Real Metric Filter
open scoped ComplexConjugate Classical Topology
namespace Gibbs.Open3.Zeros
variable {f g : ℂ → ℂ} {x z : ℂ} {A B C K L T : ℝ} {M : Multiset ℂ}
variable {t m : ℝ}

structure Chart (g : ℂ → ℂ) : Prop where
  inj : Set.InjOn g (Metric.ball 0 (9/2))
  analytic : ∀ z : ℂ, ‖z‖ < 9/2 → AnalyticAt ℂ g z
  simple : ∀ z : ℂ, ‖z‖ < 9/2 → deriv g z ≠ 0

/-- A local inverse and a nonvanishing derivative on a fixed neighborhood
suffice because the original parameter shrinks as the height increases. -/
lemma univalent (a : AnalyticAt ℂ (strength t) 0) (i : 0 < t) (j : t < 1) :
    ∀ᶠ m : ℝ in atTop, Chart (pathChange t m) := by
  have e : deriv (strength t) 0 ≠ 0 := by
    rw [(slope_eq i j).deriv]
    exact_mod_cast (slope_pos i j).ne'
  obtain ⟨r,p,h⟩ := Metric.eventually_nhds_iff.mp
    ((a.hasStrictDerivAt.eventually_left_inverse e).and
      (a.eventually_analyticAt.and (a.deriv.continuousAt.eventually_ne e)))
  filter_upwards [eventually_gt_atTop (5/r)] with m u
  have q : 0 < m := lt_trans (by positivity) u
  have y (z : ℂ) (v : ‖z‖ < 9/2) : dist (z/(m:ℂ)) 0 < r := by
    rw [dist_zero_right,norm_div,Complex.norm_of_nonneg q.le,div_lt_iff₀ q]
    linarith [(div_lt_iff₀ p).mp u]
  have d : (m:ℂ) ≠ 0 := by exact_mod_cast q.ne'
  constructor
  · intro z l w k b
    have c := (h (y z (mem_ball_zero_iff.mp l))).1
    have v := (h (y w (mem_ball_zero_iff.mp k))).1
    unfold pathChange at b
    rw [neg_inj,sub_left_inj] at b
    rw [b,v] at c
    exact (div_left_inj' d).mp c.symm
  · intro z l
    have b := (h (y z l)).2.1
    have v : AnalyticAt ℂ (fun x : ℂ => x / m) z := by
      simpa only [div_eq_mul_inv] using
        (analyticAt_id (𝕜 := ℂ) (z := z)).mul (analyticAt_const (v := (m:ℂ)⁻¹))
    exact ((b.comp' (f := fun x : ℂ => x / m) v).sub analyticAt_const).neg
  intro z l
  obtain ⟨v,b⟩ := (h (y z l)).2
  have d₁ := (hasDerivAt_id' z).div_const (m:ℂ)
  have d₂ := (v.differentiableAt.hasDerivAt.comp z d₁).sub_const (strength t 0)
  exact (show deriv (pathChange t m) z = _ from d₂.neg.deriv) ▸
    neg_ne_zero.mpr (mul_ne_zero b (div_ne_zero one_ne_zero d))

def CountsOn (f : ℂ → ℂ) (D : Set ℂ) (M : Multiset ℂ) : Prop :=
  (∀ w ∈ M, w ∈ D) ∧ ∀ w ∈ D, analyticOrderAt f w = (M.count w : ℕ∞)

theorem Chart.counts (c : Chart g) (a : Records (f ∘ g) M) :
    CountsOn f (g '' Metric.ball 0 (9/2)) (M.map g) := by
  constructor
  · intro w i
    obtain ⟨z,j,rfl⟩ := Multiset.mem_map.mp i
    exact ⟨z,mem_ball_zero_iff.mpr (a.inside z j),rfl⟩
  rintro _ ⟨z,j,rfl⟩
  have k := mem_ball_zero_iff.mp j
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (c.analytic z k) (c.simple z k),a.order z k]
  by_cases i : z ∈ M
  · rw [Multiset.count_map_eq_count g M
      (c.inj.mono fun x l => mem_ball_zero_iff.mpr (a.inside x l)) z i]
  have t : g z ∉ M.map g := by
    intro l
    obtain ⟨x,h,e⟩ := Multiset.mem_map.mp l
    exact i (c.inj (mem_ball_zero_iff.mpr (a.inside x h)) j e ▸ h)
  rw [Multiset.count_eq_zero.mpr i,Multiset.count_eq_zero.mpr t]

end Gibbs.Open3.Zeros
