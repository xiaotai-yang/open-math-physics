import ThermalSeparability.Analysis.Balance

/-! Converting the strip bound to an estimate at time zero. -/
noncomputable section
namespace ThermalSeparability.Analysis
open Real Set Filter MeasureTheory
open scoped Topology

def loss := 2 * π * exp π ^ 2

theorem loss_pos : 0 < loss := by unfold loss; positivity

theorem sinh_cap {t h : ℝ} (ht : |t| ≤ h) (hh : h ≤ 1) :
    sinh (π*t)^2 ≤ π^2 * exp π ^ 2 * h^2 := by
  have hp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) : |sinh x| ≤ x*exp π := by
    have h1 := exp_le_exp.mpr hx'
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-x + -x)) (exp_pos x).le
    rw [←exp_add,show x + (-x + -x) = -x by ring] at h2
    rw [sinh_eq,abs_of_nonneg (by linarith [exp_le_exp.mpr (neg_le_self hx)] :
        0 ≤ (exp x-exp (-x))/2)]
    nlinarith
  have hk : |sinh (π*t)| ≤ π*h*exp π := by
    have h₁ := mul_le_mul_of_nonneg_left ht pi_pos.le
    have h₂ : π*|t| ≤ π := by nlinarith [ht.trans hh,pi_pos]
    have hs : |sinh (π*t)| = |sinh (π*|t|)| := by
      rcases le_total 0 t with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h,mul_neg,sinh_neg,abs_neg]
    rw [hs]
    exact (hp (by positivity) h₂).trans (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
  have he : (π*h*exp π)^2 = π^2 * exp π ^ 2 * h^2 := by ring
  rw [← he]
  exact sq_le_sq.mpr (hk.trans (le_abs_self _))

variable {f : ℂ → ℂ} {δ : ℝ}

theorem Profile.left_small (hf : Profile f δ) {u h : ℝ} (hu : |u| ≤ h) (hh : h ≤ 1) :
    2*(1-(f (axis u)).re) ≤ loss * h^2 * cost f u := by
  have hn := hf.nonneg u
  by_cases he : u = 0
  · have hz : axis u = 0 := by simp [axis,he]
    rw [hz,hf.origin,Complex.one_re,sub_self,mul_zero]
    exact mul_nonneg (mul_nonneg loss_pos.le (sq_nonneg _)) hn
  have hs : 0 < sinh (π*u)^2 := lt_of_lt_of_le (sq_pos_of_ne_zero he)
    (sq_le_sq.mpr (sinh_lower _))
  have ha : π * (1 - (f (axis u)).re) / sinh (π*u)^2 ≤ cost f u := by
    rw [hf.eq he]
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg pi_pos.le (sub_nonneg.mpr (hf.right _))) (sq_nonneg _))
  have hb := ((div_le_iff₀ hs).mp ha).trans (mul_le_mul_of_nonneg_left (sinh_cap hu hh) hn)
  unfold loss
  apply le_of_mul_le_mul_left _ pi_pos
  linarith

theorem Profile.right_small (hf : Profile f δ) {u : ℝ} (hu : |u| ≤ 1) :
    2*(1-(f (edge u)).re) ≤ loss * cost f u := by
  have he := pow_le_pow_left₀ (cosh_pos _).le (cosh_cap hu) 2
  have ha := ((div_le_iff₀ (pow_pos (cosh_pos _) 2)).mp (hf.edge_bound u)).trans
    (mul_le_mul_of_nonneg_left he (hf.nonneg _))
  have h₁ : 1 ≤ π := by linarith [Real.two_le_pi]
  have h₂ := sub_nonneg.mpr (hf.right u)
  unfold loss
  calc
    _ ≤ 2 * (cost f u * exp π^2) := by nlinarith
    _ ≤ _ := by
      rw [show 2 * (cost f u * exp π ^ 2) = 2 * 1 * exp π ^ 2 * cost f u by ring]
      have := hf.nonneg u
      gcongr

def Budget (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Continuous f ∧ ∀ h : ℝ, 0 < h → (∫ u in -h..h, f u) ≤ x

theorem Profile.budget (hf : Profile f δ) : Budget (cost f) δ :=
  ⟨cost_cont hf.diff,fun _ hh => hf.bound hh.le⟩

theorem Budget.add {f g : ℝ → ℝ} {x y : ℝ} (hf : Budget f x) (hg : Budget g y) :
    Budget (fun u => f u + g u) (x+y) := by
  refine ⟨hf.1.add hg.1,fun h hh => ?_⟩
  rw [intervalIntegral.integral_add (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _)]
  exact add_le_add (hf.2 h hh) (hg.2 h hh)

theorem Budget.scale {f : ℝ → ℝ} {x K : ℝ} (hf : Budget f x) (hK : 0 ≤ K) :
    Budget (fun u => K * f u) (K*x) := by
  refine ⟨hf.1.const_mul _,fun h hh => ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hf.2 h hh) hK

theorem Budget.bound {f : ℝ → ℝ} {x h y : ℝ} (hf : Budget f x) (hh : 0 < h)
    (he : ∀ u, |u| ≤ h → y ≤ f u) : 2*h*y ≤ x := by
  have ht := intervalIntegral.integral_mono_on (neg_le_self hh.le)
    ((continuous_const (y := y)).intervalIntegrable (-h) h (μ := volume))
    (hf.1.intervalIntegrable _ _) (fun u hu => he _ (abs_le.mpr hu))
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  linarith [hf.2 h hh]

theorem fourth_root {δ H x L : ℝ} (hd : 0 ≤ δ) (hh : δ ≤ H) (hl : 0 < L)
    (h : ∀ u : ℝ, 0 < u → u ≤ 1 → u*x^2 ≤ L*(δ+u^2*H)) :
    x ≤ √(2*L) * (δ*H) ^ (1/4:ℝ) := by
  have hp := hd.trans hh
  rcases hd.eq_or_lt with he|he
  · subst δ
    rw [zero_mul,zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero]
    by_contra! hx
    have hh' (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) : x^2 ≤ L*H*u := by
      apply le_of_mul_le_mul_left _ hu
      exact (h u hu hu').trans_eq (by ring)
    let v := x^2 / (L*H+1)
    have hv : 0 < v := by unfold v; positivity
    have hv' := hh' (min v 1) (lt_min hv one_pos) (min_le_right _ _)
    have h₁ := hv'.trans (mul_le_mul_of_nonneg_left (min_le_left v 1) (by positivity))
    have h₂ : (L*H+1)*v = x^2 := mul_div_cancel₀ _ (by positivity)
    nlinarith
  have hh' := he.trans_le hh
  let u := √(δ/H)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := sqrt_le_one.mpr ((div_le_one hh').mpr hh)
  have hu2 : u^2 * H = δ := by rw [show u = _ from rfl, sq_sqrt (by positivity),div_mul_cancel₀ _ hh'.ne']
  have hs : u * √(δ*H) = δ := by
    unfold u
    rw [← sqrt_mul (by positivity), show δ/H*(δ*H) = δ^2 by field_simp, sqrt_sq hd]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),← rpow_mul_natCast (by positivity),
    show (1/4:ℝ)*↑(2:ℕ) = 1/2 by norm_num, ← sqrt_eq_rpow]
  apply le_of_mul_le_mul_left _ hu
  calc
    _ ≤ _ := h u hu hu'
    _ = _ := by rw [hu2]; linear_combination -2*L*hs

end ThermalSeparability.Analysis
