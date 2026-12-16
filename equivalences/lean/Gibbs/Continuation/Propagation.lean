import Gibbs.Continuation.Order

/-! # A bound at the far endpoint from high order matching at the origin -/
noncomputable section
open Real Filter Metric Set
open scoped Topology
namespace Gibbs.Continuation
variable {K δ a t R r B C q : ℝ} {w z : ℂ} {f g h : ℂ → ℂ} {m n : ℕ}
def Bounded (K δ B : ℝ) (f : ℂ → ℂ) :=
  ∀ z, Near K δ z → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ B

lemma propagate (u : 0 ≤ K) (p : 0 < a) (e : a*(1+π) < δ)
    (b : Bounded K δ B f) (v : Vanishes (n+1) f) :
    ‖f K‖ ≤ B * (node a K / node a (K+a))^(n+1) := by
  obtain ⟨l,j,r⟩ := radius p u
  have y : (f ∘ arc a) 0 = 0 := by simp [v.at_zero (Nat.succ_pos _)]
  have t := v.pull (holo (a := a) (z := 0) (by simp)) (start a)
  have m : (fun z => (f ∘ arc a) z - (f ∘ arc a) 0) =o[𝓝 (0:ℂ)]
      (fun z => (z-0) ^ n) := by simpa only [y,sub_zero] using t
  have d : DifferentiableOn ℂ (f ∘ arc a) (Metric.ball 0 (node a (K+a))) := by
    intro z h
    have i : ‖z‖ < node a (K+a) := by simpa using h
    exact ((b _ (near u p e i)).1.comp z (holo (i.trans r))).differentiableWithinAt
  have g : MapsTo (f ∘ arc a) (Metric.ball 0 (node a (K+a))) (closedBall ((f ∘ arc a) 0) B) := by
    intro z h
    simpa only [mem_closedBall,y,dist_zero_right,Function.comp_apply] using
      (b _ (near u p e (z := z) (by simpa using h))).2
  have h : (node a K:ℂ) ∈ Metric.ball (0:ℂ) (node a (K+a)) := by simpa [abs_of_nonneg l] using j
  simpa only [y,dist_zero_right,Function.comp_apply,endpoint p,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg l] using Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      d g (n := n) (by simpa only [norm_pow] using m.norm_right) h

theorem uniform (u : 0 ≤ K) (p : 0 < δ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (m : ℕ), 0 < m → ∀ (B : ℝ) (f : ℂ → ℂ),
      Bounded K δ B f → Vanishes m f → ‖f K‖ ≤ B*q^m := by
  let a := δ/(1+π)/2
  have i := pi_pos
  have w : 0 < a := by unfold a;positivity
  have y : a*(1+π) < δ := by
    unfold a
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨l,j,_⟩ := radius w u
  refine ⟨_,div_nonneg l (l.trans j.le),(div_lt_one (l.trans_lt j)).mpr j,?_⟩
  rintro (_|n) v B f b t
  · omega
  exact propagate u w y b t

end Gibbs.Continuation
